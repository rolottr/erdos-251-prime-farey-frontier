/*
 * Dual-verified high-precision Farey denominator lower bound for Erdos #251:
 *   S = sum_{n >= 1} p_n / 2^n
 *
 * Implementation A: Segmented odd-only Eratosthenes sieve (256 KB blocks) -> direct 64-bit limb
 *                   accumulation of A_N = sum_{n=1}^N p_n * 2^{N - n}.
 * Implementation B: Independent mod-30 wheel segmented sieve (8 bits per 30 integers, 1.96M block)
 *                   -> independent limb accumulation B_N.
 *   Both must agree bit-for-bit (A_N == B_N and p_{N+1}^A == p_{N+1}^B) before Half-GCD runs!
 *
 * Half-GCD (Schonhage-Moller recursive HGCD over libgmp) computes the exact optimal
 * Farey bracket a1/b1 < L/D < S < U/D < a2/b2 with a2*b1 - a1*b2 = 1 and mediant inside (L/D, U/D),
 * proving every rational p/q in [L/D, U/D] has q >= b1 + b2.
 */
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

extern "C" {
typedef struct {
    int _mp_alloc;
    int _mp_size;
    unsigned long *_mp_d;
} __mpz_struct;
typedef __mpz_struct mpz_t[1];
typedef __mpz_struct *mpz_ptr;
typedef const __mpz_struct *mpz_srcptr;

void __gmpz_init(mpz_ptr);
void __gmpz_init_set_ui(mpz_ptr, unsigned long);
void __gmpz_init_set(mpz_ptr, mpz_srcptr);
void __gmpz_clear(mpz_ptr);
void __gmpz_set(mpz_ptr, mpz_srcptr);
void __gmpz_set_ui(mpz_ptr, unsigned long);
void __gmpz_add(mpz_ptr, mpz_srcptr, mpz_srcptr);
void __gmpz_add_ui(mpz_ptr, mpz_srcptr, unsigned long);
void __gmpz_sub(mpz_ptr, mpz_srcptr, mpz_srcptr);
void __gmpz_sub_ui(mpz_ptr, mpz_srcptr, unsigned long);
void __gmpz_mul(mpz_ptr, mpz_srcptr, mpz_srcptr);
void __gmpz_mul_ui(mpz_ptr, mpz_srcptr, unsigned long);
void __gmpz_mul_2exp(mpz_ptr, mpz_srcptr, unsigned long);
void __gmpz_fdiv_qr(mpz_ptr, mpz_ptr, mpz_srcptr, mpz_srcptr);
void __gmpz_tdiv_q_2exp(mpz_ptr, mpz_srcptr, unsigned long);
void __gmpz_import(mpz_ptr, size_t, int, size_t, int, size_t, const void *);
int  __gmpz_cmp(mpz_srcptr, mpz_srcptr);
int  __gmpz_cmp_ui(mpz_srcptr, unsigned long);
size_t __gmpz_sizeinbase(mpz_srcptr, int);
char *__gmpz_get_str(char *, int, mpz_srcptr);
void __gmpz_swap(mpz_ptr, mpz_ptr);
}

// Compact standalone SHA-256 for exact decimal-string fingerprinting
struct SHA256 {
    uint32_t h[8];
    uint8_t buf[64];
    size_t blen;
    uint64_t total;
    static inline uint32_t rotr(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }
    void init() {
        h[0]=0x6a09e667; h[1]=0xbb67ae85; h[2]=0x3c6ef372; h[3]=0xa54ff53a;
        h[4]=0x510e527f; h[5]=0x9b05688c; h[6]=0x1f83d9ab; h[7]=0x5be0cd19;
        blen = 0; total = 0;
    }
    void block(const uint8_t *p) {
        static const uint32_t K[64] = {
            0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
            0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
            0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
            0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
            0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
            0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
            0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
            0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
        };
        uint32_t w[64];
        for (int i = 0; i < 16; i++)
            w[i] = ((uint32_t)p[4*i]<<24)|((uint32_t)p[4*i+1]<<16)|((uint32_t)p[4*i+2]<<8)|p[4*i+3];
        for (int i = 16; i < 64; i++) {
            uint32_t s0 = rotr(w[i-15],7)^rotr(w[i-15],18)^(w[i-15]>>3);
            uint32_t s1 = rotr(w[i-2],17)^rotr(w[i-2],19)^(w[i-2]>>10);
            w[i] = w[i-16] + s0 + w[i-7] + s1;
        }
        uint32_t a=h[0],b=h[1],c=h[2],d=h[3],e=h[4],f=h[5],g=h[6],hh=h[7];
        for (int i = 0; i < 64; i++) {
            uint32_t S1 = rotr(e,6)^rotr(e,11)^rotr(e,25);
            uint32_t ch = (e&f)^((~e)&g);
            uint32_t t1 = hh + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr(a,2)^rotr(a,13)^rotr(a,22);
            uint32_t maj = (a&b)^(a&c)^(b&c);
            uint32_t t2 = S0 + maj;
            hh=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
        }
        h[0]+=a; h[1]+=b; h[2]+=c; h[3]+=d; h[4]+=e; h[5]+=f; h[6]+=g; h[7]+=hh;
    }
    void update(const void *data, size_t len) {
        const uint8_t *p = (const uint8_t *)data;
        total += len;
        if (blen) {
            size_t take = std::min(len, 64 - blen);
            memcpy(buf + blen, p, take);
            blen += take; p += take; len -= take;
            if (blen == 64) { block(buf); blen = 0; }
        }
        while (len >= 64) { block(p); p += 64; len -= 64; }
        if (len) { memcpy(buf, p, len); blen = len; }
    }
    std::string hex() {
        uint64_t bits = total * 8;
        uint8_t pad = 0x80; update(&pad, 1);
        uint8_t z = 0;
        while (blen != 56) update(&z, 1);
        uint8_t lb[8];
        for (int i = 0; i < 8; i++) lb[i] = (uint8_t)(bits >> (56 - 8*i));
        update(lb, 8);
        char out[65];
        for (int i = 0; i < 8; i++) sprintf(out + 8*i, "%08x", h[i]);
        return std::string(out, 64);
    }
};

static inline size_t bitlen(mpz_srcptr x) {
    if (x->_mp_size == 0) return 0;
    return __gmpz_sizeinbase(x, 2);
}

static std::string to_dec(mpz_srcptr x) {
    size_t len = __gmpz_sizeinbase(x, 10) + 2;
    std::string s(len, 0);
    __gmpz_get_str(&s[0], 10, x);
    s.resize(strlen(s.c_str()));
    return s;
}

static inline void add_shifted_limb(std::vector<uint64_t> &limbs, uint64_t val, uint64_t shift) {
    size_t idx = (size_t)(shift >> 6);
    int bit = (int)(shift & 63);
    __uint128_t add = ((__uint128_t)val) << bit;
    uint64_t lo = (uint64_t)add;
    uint64_t hi = (uint64_t)(add >> 64);
    __uint128_t s0 = (__uint128_t)limbs[idx] + lo;
    limbs[idx] = (uint64_t)s0;
    uint64_t carry = (uint64_t)(s0 >> 64) + hi;
    size_t j = idx + 1;
    while (carry) {
        __uint128_t sj = (__uint128_t)limbs[j] + carry;
        limbs[j] = (uint64_t)sj;
        carry = (uint64_t)(sj >> 64);
        j++;
    }
}

static uint64_t prime_upper_bound(uint64_t N) {
    if (N < 100) return 600;
    double d = (double)(N + 2);
    double lg = std::log(d);
    double llg = std::log(lg);
    return (uint64_t)(d * (lg + llg) * 1.05) + 10000;
}

// Implementation A: Odd-only bit-packed segmented Eratosthenes sieve (256 KB blocks)
static uint64_t build_impl_A(uint64_t N, mpz_ptr A_out) {
    uint64_t lim = prime_upper_bound(N + 1);
    uint64_t sq = (uint64_t)std::sqrt((double)lim) + 2;
    std::vector<uint8_t> small_comp(sq + 1, 0);
    std::vector<uint32_t> small_primes;
    for (uint64_t i = 2; i <= sq; ++i) {
        if (!small_comp[i]) {
            if (i >= 3) small_primes.push_back((uint32_t)i);
            for (uint64_t j = i * i; j <= sq; j += i) small_comp[j] = 1;
        }
    }

    size_t nlimbs = (size_t)((N + 192) / 64) + 4;
    std::vector<uint64_t> limbs(nlimbs, 0);

    // n = 1 -> p_1 = 2
    uint64_t count = 1;
    add_shifted_limb(limbs, 2, N - 1);

    // Odd numbers represented as k = (x - 1) / 2, x = 2k + 1
    static constexpr uint64_t SEG_BYTES = 1ULL << 18; // 256 KB = 2,097,152 odd numbers (span 4,194,304)
    static constexpr uint64_t SEG_ODDS = SEG_BYTES * 8;
    std::vector<uint8_t> seg(SEG_BYTES);
    std::vector<uint64_t> next_k(small_primes.size());
    for (size_t i = 0; i < small_primes.size(); ++i) {
        uint64_t p = small_primes[i];
        next_k[i] = (p * p - 1) >> 1;
    }

    uint64_t p_next = 0;
    for (uint64_t low_k = 1; count <= N; low_k += SEG_ODDS) {
        uint64_t high_k = low_k + SEG_ODDS;
        uint64_t high_x = 2 * high_k + 1;
        std::memset(seg.data(), 0, SEG_BYTES);
        for (size_t i = 0; i < small_primes.size(); ++i) {
            uint64_t p = small_primes[i];
            if (p * p >= high_x) break;
            uint64_t k = next_k[i];
            if (k < low_k) {
                uint64_t rem = (low_k - k) % p;
                k = low_k + (rem ? (p - rem) : 0);
            }
            for (; k < high_k; k += p) {
                uint64_t off = k - low_k;
                seg[off >> 3] |= (uint8_t)(1u << (off & 7));
            }
            next_k[i] = k;
        }
        for (uint64_t b = 0; b < SEG_BYTES; ++b) {
            uint8_t inv = (uint8_t)(~seg[b]);
            while (inv) {
                int tz = __builtin_ctz((unsigned)inv);
                inv &= (uint8_t)(inv - 1);
                uint64_t x = 2 * (low_k + (b << 3) + (uint64_t)tz) + 1;
                count++;
                if (count <= N) {
                    add_shifted_limb(limbs, x, N - count);
                } else {
                    p_next = x;
                    goto done_A;
                }
            }
        }
    }
done_A:
    __gmpz_import(A_out, nlimbs, -1, sizeof(uint64_t), 0, 0, limbs.data());
    return p_next;
}

// Implementation B: Independent mod-30 wheel segmented sieve (8 bits per 30 numbers)
static uint64_t build_impl_B(uint64_t N, mpz_ptr B_out) {
    static const uint32_t WRES[8] = {1, 7, 11, 13, 17, 19, 23, 29};
    int8_t res_to_bit[30];
    std::memset(res_to_bit, -1, sizeof(res_to_bit));
    for (int i = 0; i < 8; ++i) res_to_bit[WRES[i]] = (int8_t)i;

    uint64_t lim = prime_upper_bound(N + 1);
    uint64_t sq = (uint64_t)std::sqrt((double)lim) + 2;
    std::vector<uint8_t> small_comp(sq + 1, 0);
    std::vector<uint32_t> sp; // primes >= 7
    for (uint64_t i = 2; i <= sq; ++i) {
        if (!small_comp[i]) {
            if (i >= 7) sp.push_back((uint32_t)i);
            for (uint64_t j = i * i; j <= sq; j += i) small_comp[j] = 1;
        }
    }

    size_t nlimbs = (size_t)((N + 192) / 64) + 4;
    std::vector<uint64_t> limbs(nlimbs, 0);

    // Handle p = 2, 3, 5 explicitly
    uint64_t count = 0;
    uint64_t p_next = 0;
    auto emit_prime = [&](uint64_t p) -> bool {
        count++;
        if (count <= N) {
            add_shifted_limb(limbs, p, N - count);
            return false;
        } else {
            p_next = p;
            return true;
        }
    };
    if (emit_prime(2)) goto done_B;
    if (emit_prime(3)) goto done_B;
    if (emit_prime(5)) goto done_B;

    {
        // Segment covers SEG_BYTES * 30 integers (65,536 * 30 = 1,966,080 integers)
        static constexpr uint64_t SEG_BYTES = 1ULL << 16;
        std::vector<uint8_t> seg(SEG_BYTES);
        // For each prime p >= 7 and each of 8 wheel residues r, precompute next multiple byte & bit
        // Actually even simpler & super clean: for each prime p, step through its 8 coprime multipliers!
        for (uint64_t low_blk = 0; count <= N; low_blk += SEG_BYTES) {
            uint64_t high_blk = low_blk + SEG_BYTES;
            uint64_t low_x = low_blk * 30ULL;
            uint64_t high_x = high_blk * 30ULL;
            std::memset(seg.data(), 0, SEG_BYTES);
            if (low_blk == 0) seg[0] |= 1u; // 1 is not prime!

            for (uint32_t p32 : sp) {
                uint64_t p = p32;
                uint64_t p2 = p * p;
                if (p2 >= high_x) break;
                uint64_t start_m = (low_x > p2) ? ((low_x + p - 1) / p) : p;
                // Advance start_m to each residue mod 30 coprime to 30, then stride by 30*p!
                uint64_t base_m30 = (start_m / 30ULL) * 30ULL;
                for (int ri = 0; ri < 8; ++ri) {
                    uint64_t m = base_m30 + WRES[ri];
                    if (m < start_m) m += 30ULL;
                    uint64_t x = m * p;
                    if (x >= high_x) continue;
                    uint8_t mask = (uint8_t)(1u << res_to_bit[x % 30ULL]);
                    uint64_t idx = x / 30ULL - low_blk;
                    for (; idx < SEG_BYTES; idx += p) {
                        seg[idx] |= mask;
                    }
                }
            }

            for (uint64_t b = 0; b < SEG_BYTES; ++b) {
                uint8_t inv = (uint8_t)(~seg[b]);
                uint64_t base = (low_blk + b) * 30ULL;
                while (inv) {
                    int tz = __builtin_ctz((unsigned)inv);
                    inv &= (uint8_t)(inv - 1);
                    if (emit_prime(base + WRES[tz])) goto done_B;
                }
            }
        }
    }
done_B:
    __gmpz_import(B_out, nlimbs, -1, sizeof(uint64_t), 0, 0, limbs.data());
    return p_next;
}

// 2x2 nonnegative integer matrix M = [[u00, u01], [u10, u11]] with det(M) = (-1)^parity
struct Mat2 {
    mpz_t u00, u01, u10, u11;
    int parity;
    Mat2() : parity(0) {
        __gmpz_init_set_ui(u00, 1); __gmpz_init_set_ui(u01, 0);
        __gmpz_init_set_ui(u10, 0); __gmpz_init_set_ui(u11, 1);
    }
    ~Mat2() {
        __gmpz_clear(u00); __gmpz_clear(u01); __gmpz_clear(u10); __gmpz_clear(u11);
    }
    Mat2(const Mat2 &) = delete;
    Mat2 &operator=(const Mat2 &) = delete;
};

static void mat_mul(Mat2 &C, const Mat2 &A, const Mat2 &B) {
    mpz_t t1, t2, r00, r01, r10, r11;
    __gmpz_init(t1); __gmpz_init(t2);
    __gmpz_init(r00); __gmpz_init(r01); __gmpz_init(r10); __gmpz_init(r11);
    __gmpz_mul(t1, A.u00, B.u00); __gmpz_mul(t2, A.u01, B.u10); __gmpz_add(r00, t1, t2);
    __gmpz_mul(t1, A.u00, B.u01); __gmpz_mul(t2, A.u01, B.u11); __gmpz_add(r01, t1, t2);
    __gmpz_mul(t1, A.u10, B.u00); __gmpz_mul(t2, A.u11, B.u10); __gmpz_add(r10, t1, t2);
    __gmpz_mul(t1, A.u10, B.u01); __gmpz_mul(t2, A.u11, B.u11); __gmpz_add(r11, t1, t2);
    __gmpz_swap(C.u00, r00); __gmpz_swap(C.u01, r01);
    __gmpz_swap(C.u10, r10); __gmpz_swap(C.u11, r11);
    C.parity = A.parity ^ B.parity;
    __gmpz_clear(t1); __gmpz_clear(t2);
    __gmpz_clear(r00); __gmpz_clear(r01); __gmpz_clear(r10); __gmpz_clear(r11);
}

static bool apply_inv_safe(const Mat2 &M, mpz_srcptr a_in, mpz_srcptr b_in, mpz_ptr a_out, mpz_ptr b_out) {
    mpz_t t1, t2, na, nb;
    __gmpz_init(t1); __gmpz_init(t2); __gmpz_init(na); __gmpz_init(nb);
    if (M.parity == 0) {
        __gmpz_mul(t1, M.u11, a_in); __gmpz_mul(t2, M.u01, b_in); __gmpz_sub(na, t1, t2);
        __gmpz_mul(t1, M.u00, b_in); __gmpz_mul(t2, M.u10, a_in); __gmpz_sub(nb, t1, t2);
    } else {
        __gmpz_mul(t1, M.u01, b_in); __gmpz_mul(t2, M.u11, a_in); __gmpz_sub(na, t1, t2);
        __gmpz_mul(t1, M.u10, a_in); __gmpz_mul(t2, M.u00, b_in); __gmpz_sub(nb, t1, t2);
    }
    bool ok = (__gmpz_cmp_ui(nb, 0) > 0 && __gmpz_cmp(na, nb) >= 0);
    if (ok) {
        __gmpz_swap(a_out, na);
        __gmpz_swap(b_out, nb);
    }
    __gmpz_clear(t1); __gmpz_clear(t2); __gmpz_clear(na); __gmpz_clear(nb);
    return ok;
}

static void hgcd_rec(mpz_srcptr a_in, mpz_srcptr b_in, Mat2 &M_out) {
    size_t n = bitlen(a_in);
    size_t m = n / 2 + 1;
    if (bitlen(b_in) <= m) return;

    if (n <= 4096) {
        mpz_t a, b, q, r, t;
        __gmpz_init_set(a, a_in); __gmpz_init_set(b, b_in);
        __gmpz_init(q); __gmpz_init(r); __gmpz_init(t);
        while (bitlen(b) > m) {
            __gmpz_fdiv_qr(q, r, a, b);
            if (__gmpz_cmp_ui(r, 0) == 0) break;
            __gmpz_mul(t, q, M_out.u00); __gmpz_add(t, t, M_out.u01);
            __gmpz_set(M_out.u01, M_out.u00); __gmpz_swap(M_out.u00, t);
            __gmpz_mul(t, q, M_out.u10); __gmpz_add(t, t, M_out.u11);
            __gmpz_set(M_out.u11, M_out.u10); __gmpz_swap(M_out.u10, t);
            M_out.parity ^= 1;
            __gmpz_swap(a, b);
            __gmpz_swap(b, r);
        }
        __gmpz_clear(a); __gmpz_clear(b); __gmpz_clear(q); __gmpz_clear(r); __gmpz_clear(t);
        return;
    }

    mpz_t a1, b1;
    __gmpz_init(a1); __gmpz_init(b1);
    __gmpz_tdiv_q_2exp(a1, a_in, m);
    __gmpz_tdiv_q_2exp(b1, b_in, m);
    Mat2 R;
    hgcd_rec(a1, b1, R);
    __gmpz_clear(a1); __gmpz_clear(b1);

    mpz_t a, b, q, r, t;
    __gmpz_init_set(a, a_in); __gmpz_init_set(b, b_in);
    __gmpz_init(q); __gmpz_init(r); __gmpz_init(t);

    if (!apply_inv_safe(R, a_in, b_in, a, b)) {
        __gmpz_set_ui(R.u00, 1); __gmpz_set_ui(R.u01, 0);
        __gmpz_set_ui(R.u10, 0); __gmpz_set_ui(R.u11, 1);
        R.parity = 0;
        __gmpz_set(a, a_in); __gmpz_set(b, b_in);
    }

    if (bitlen(b) <= m) {
        __gmpz_swap(M_out.u00, R.u00); __gmpz_swap(M_out.u01, R.u01);
        __gmpz_swap(M_out.u10, R.u10); __gmpz_swap(M_out.u11, R.u11);
        M_out.parity = R.parity;
        __gmpz_clear(a); __gmpz_clear(b); __gmpz_clear(q); __gmpz_clear(r); __gmpz_clear(t);
        return;
    }

    __gmpz_fdiv_qr(q, r, a, b);
    if (__gmpz_cmp_ui(r, 0) == 0) {
        __gmpz_swap(M_out.u00, R.u00); __gmpz_swap(M_out.u01, R.u01);
        __gmpz_swap(M_out.u10, R.u10); __gmpz_swap(M_out.u11, R.u11);
        M_out.parity = R.parity;
        __gmpz_clear(a); __gmpz_clear(b); __gmpz_clear(q); __gmpz_clear(r); __gmpz_clear(t);
        return;
    }
    __gmpz_mul(t, q, R.u00); __gmpz_add(t, t, R.u01);
    __gmpz_set(R.u01, R.u00); __gmpz_swap(R.u00, t);
    __gmpz_mul(t, q, R.u10); __gmpz_add(t, t, R.u11);
    __gmpz_set(R.u11, R.u10); __gmpz_swap(R.u10, t);
    R.parity ^= 1;
    __gmpz_swap(a, b);
    __gmpz_swap(b, r);

    if (bitlen(b) <= m) {
        __gmpz_swap(M_out.u00, R.u00); __gmpz_swap(M_out.u01, R.u01);
        __gmpz_swap(M_out.u10, R.u10); __gmpz_swap(M_out.u11, R.u11);
        M_out.parity = R.parity;
        __gmpz_clear(a); __gmpz_clear(b); __gmpz_clear(q); __gmpz_clear(r); __gmpz_clear(t);
        return;
    }

    size_t l = bitlen(a);
    size_t k = (2 * m > l) ? (2 * m - l) : 0;
    if (k >= l || bitlen(b) <= k) {
        __gmpz_swap(M_out.u00, R.u00); __gmpz_swap(M_out.u01, R.u01);
        __gmpz_swap(M_out.u10, R.u10); __gmpz_swap(M_out.u11, R.u11);
        M_out.parity = R.parity;
        __gmpz_clear(a); __gmpz_clear(b); __gmpz_clear(q); __gmpz_clear(r); __gmpz_clear(t);
        return;
    }
    mpz_t a2, b2;
    __gmpz_init(a2); __gmpz_init(b2);
    __gmpz_tdiv_q_2exp(a2, a, k);
    __gmpz_tdiv_q_2exp(b2, b, k);
    Mat2 S;
    hgcd_rec(a2, b2, S);
    __gmpz_clear(a2); __gmpz_clear(b2);

    mpz_t sa, sb;
    __gmpz_init(sa); __gmpz_init(sb);
    if (apply_inv_safe(S, a, b, sa, sb)) {
        mat_mul(M_out, R, S);
    } else {
        __gmpz_swap(M_out.u00, R.u00); __gmpz_swap(M_out.u01, R.u01);
        __gmpz_swap(M_out.u10, R.u10); __gmpz_swap(M_out.u11, R.u11);
        M_out.parity = R.parity;
    }
    __gmpz_clear(sa); __gmpz_clear(sb);
    __gmpz_clear(a); __gmpz_clear(b); __gmpz_clear(q); __gmpz_clear(r); __gmpz_clear(t);
}

static void fast_farey_bracket(mpz_srcptr L_in, mpz_srcptr U_in, mpz_srcptr D_in,
                               mpz_ptr a1_out, mpz_ptr b1_out, mpz_ptr a2_out, mpz_ptr b2_out) {
    mpz_t diff;
    __gmpz_init(diff);
    __gmpz_sub(diff, U_in, L_in);
    size_t nD = bitlen(D_in);
    size_t nW = bitlen(diff);
    __gmpz_clear(diff);
    size_t stop_bits = (nD + nW) / 2 + 512;

    Mat2 M;
    mpz_t aL, bL, aU, bU;
    __gmpz_init_set(aL, L_in); __gmpz_init_set(bL, D_in);
    __gmpz_init_set(aU, U_in); __gmpz_init_set(bU, D_in);

    while (bitlen(bL) > stop_bits + 256) {
        size_t cur = bitlen(aL);
        size_t keep = std::min(cur, 2 * (cur - stop_bits));
        if (keep < 128) break;
        size_t shift = cur - keep;
        mpz_t ta, tb;
        __gmpz_init(ta); __gmpz_init(tb);
        __gmpz_tdiv_q_2exp(ta, aL, shift);
        __gmpz_tdiv_q_2exp(tb, bL, shift);
        Mat2 step;
        hgcd_rec(ta, tb, step);
        __gmpz_clear(ta); __gmpz_clear(tb);
        if (__gmpz_cmp_ui(step.u00, 1) == 0 && __gmpz_cmp_ui(step.u01, 0) == 0 &&
            __gmpz_cmp_ui(step.u10, 0) == 0 && __gmpz_cmp_ui(step.u11, 1) == 0) {
            mpz_t q, r, t; __gmpz_init(q); __gmpz_init(r); __gmpz_init(t);
            __gmpz_fdiv_qr(q, r, aL, bL);
            __gmpz_mul(t, q, M.u00); __gmpz_add(t, t, M.u01); __gmpz_set(M.u01, M.u00); __gmpz_swap(M.u00, t);
            __gmpz_mul(t, q, M.u10); __gmpz_add(t, t, M.u11); __gmpz_set(M.u11, M.u10); __gmpz_swap(M.u10, t);
            M.parity ^= 1;
            __gmpz_swap(aL, bL); __gmpz_swap(bL, r);
            __gmpz_mul(t, q, bU); __gmpz_sub(r, aU, t); __gmpz_swap(aU, bU); __gmpz_swap(bU, r);
            __gmpz_clear(q); __gmpz_clear(r); __gmpz_clear(t);
            continue;
        }
        mpz_t naL, nbL, naU, nbU;
        __gmpz_init(naL); __gmpz_init(nbL); __gmpz_init(naU); __gmpz_init(nbU);
        if (apply_inv_safe(step, aL, bL, naL, nbL) && apply_inv_safe(step, aU, bU, naU, nbU)) {
            __gmpz_swap(aL, naL); __gmpz_swap(bL, nbL);
            __gmpz_swap(aU, naU); __gmpz_swap(bU, nbU);
            mat_mul(M, M, step);
        } else {
            mpz_t q, r, t; __gmpz_init(q); __gmpz_init(r); __gmpz_init(t);
            __gmpz_fdiv_qr(q, r, aL, bL);
            __gmpz_mul(t, q, M.u00); __gmpz_add(t, t, M.u01); __gmpz_set(M.u01, M.u00); __gmpz_swap(M.u00, t);
            __gmpz_mul(t, q, M.u10); __gmpz_add(t, t, M.u11); __gmpz_set(M.u11, M.u10); __gmpz_swap(M.u10, t);
            M.parity ^= 1;
            __gmpz_swap(aL, bL); __gmpz_swap(bL, r);
            __gmpz_mul(t, q, bU); __gmpz_sub(r, aU, t); __gmpz_swap(aU, bU); __gmpz_swap(bU, r);
            __gmpz_clear(q); __gmpz_clear(r); __gmpz_clear(t);
        }
        __gmpz_clear(naL); __gmpz_clear(nbL); __gmpz_clear(naU); __gmpz_clear(nbU);
    }

    mpz_t q1, r1, q2, r2, t;
    __gmpz_init(q1); __gmpz_init(r1); __gmpz_init(q2); __gmpz_init(r2); __gmpz_init(t);
    while (true) {
        __gmpz_fdiv_qr(q1, r1, aL, bL);
        __gmpz_fdiv_qr(q2, r2, aU, bU);
        if (__gmpz_cmp(q1, q2) != 0 || __gmpz_cmp_ui(r1, 0) == 0 || __gmpz_cmp_ui(r2, 0) == 0) {
            mpz_srcptr minq = (__gmpz_cmp(q1, q2) <= 0) ? q1 : q2;
            mpz_t pA, qA, lhs, rhs;
            __gmpz_init(pA); __gmpz_init(qA); __gmpz_init(lhs); __gmpz_init(rhs);
            __gmpz_mul(pA, minq, M.u00); __gmpz_add(pA, pA, M.u01);
            __gmpz_mul(qA, minq, M.u10); __gmpz_add(qA, qA, M.u11);
            __gmpz_mul(lhs, pA, M.u10);
            __gmpz_mul(rhs, M.u00, qA);
            if (__gmpz_cmp(lhs, rhs) < 0) {
                __gmpz_set(a1_out, pA); __gmpz_set(b1_out, qA);
                __gmpz_set(a2_out, M.u00); __gmpz_set(b2_out, M.u10);
            } else {
                __gmpz_set(a1_out, M.u00); __gmpz_set(b1_out, M.u10);
                __gmpz_set(a2_out, pA); __gmpz_set(b2_out, qA);
            }
            __gmpz_clear(pA); __gmpz_clear(qA); __gmpz_clear(lhs); __gmpz_clear(rhs);
            break;
        }
        __gmpz_mul(t, q1, M.u00); __gmpz_add(t, t, M.u01);
        __gmpz_set(M.u01, M.u00); __gmpz_swap(M.u00, t);
        __gmpz_mul(t, q1, M.u10); __gmpz_add(t, t, M.u11);
        __gmpz_set(M.u11, M.u10); __gmpz_swap(M.u10, t);
        M.parity ^= 1;
        __gmpz_swap(aL, bL); __gmpz_swap(bL, r1);
        __gmpz_swap(aU, bU); __gmpz_swap(bU, r2);
    }
    __gmpz_clear(aL); __gmpz_clear(bL); __gmpz_clear(aU); __gmpz_clear(bU);
    __gmpz_clear(q1); __gmpz_clear(r1); __gmpz_clear(q2); __gmpz_clear(r2); __gmpz_clear(t);
}

int main(int argc, char **argv) {
    uint64_t N = (argc > 1) ? std::strtoull(argv[1], nullptr, 10) : 66500ULL;
    const char *dump_path = (argc > 2) ? argv[2] : nullptr;

    mpz_t A, B_sum, L, U, D;
    __gmpz_init(A); __gmpz_init(B_sum); __gmpz_init(L); __gmpz_init(U);
    __gmpz_init_set_ui(D, 1); __gmpz_mul_2exp(D, D, (unsigned long)(N + 1));

    auto t0 = std::chrono::steady_clock::now();
    uint64_t p_next_A = build_impl_A(N, A);
    double dtA = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

    auto t1 = std::chrono::steady_clock::now();
    uint64_t p_next_B = build_impl_B(N, B_sum);
    double dtB = std::chrono::duration<double>(std::chrono::steady_clock::now() - t1).count();

    if (__gmpz_cmp(A, B_sum) != 0 || p_next_A != p_next_B) {
        fprintf(stderr, "FATAL: Impl A and Impl B DISAGREE (p_next A=%llu B=%llu)!\n",
                (unsigned long long)p_next_A, (unsigned long long)p_next_B);
        return 1;
    }
    __gmpz_clear(B_sum); // free before HGCD to minimize peak RAM!

    // C_N = 2*(N^2 + 4N + 6); 2*C_N = 4*(N^2 + 4N + 6)
    mpz_t twoCN, mpN;
    __gmpz_init(twoCN); __gmpz_init_set_ui(mpN, (unsigned long)N);
    __gmpz_mul(twoCN, mpN, mpN);
    __gmpz_add_ui(twoCN, twoCN, (unsigned long)(4ULL * N + 6ULL));
    __gmpz_mul_2exp(twoCN, twoCN, 2);
    __gmpz_clear(mpN);

    __gmpz_mul_2exp(L, A, 1); __gmpz_add_ui(L, L, (unsigned long)p_next_A);
    __gmpz_mul_2exp(U, A, 1); __gmpz_add(U, U, twoCN);
    __gmpz_clear(twoCN);
    __gmpz_clear(A);

    auto t2 = std::chrono::steady_clock::now();
    mpz_t a1, b1, a2, b2, qmin;
    __gmpz_init(a1); __gmpz_init(b1); __gmpz_init(a2); __gmpz_init(b2); __gmpz_init(qmin);
    fast_farey_bracket(L, U, D, a1, b1, a2, b2);
    __gmpz_add(qmin, b1, b2);
    double dtCF = std::chrono::duration<double>(std::chrono::steady_clock::now() - t2).count();

    // Exact self-certification of Farey parents!
    mpz_t tL, tR, det, am;
    __gmpz_init(tL); __gmpz_init(tR); __gmpz_init(det); __gmpz_init(am);
    __gmpz_mul(tL, a2, b1); __gmpz_mul(tR, a1, b2); __gmpz_sub(det, tL, tR);
    bool det_ok = (__gmpz_cmp_ui(det, 1) == 0);
    __gmpz_mul(tL, a1, D); __gmpz_mul(tR, L, b1);
    bool lo_ok = (__gmpz_cmp(tL, tR) < 0);
    __gmpz_mul(tL, U, b2); __gmpz_mul(tR, a2, D);
    bool hi_ok = (__gmpz_cmp(tL, tR) < 0);
    __gmpz_add(am, a1, a2);
    __gmpz_mul(tL, L, qmin); __gmpz_mul(tR, am, D);
    bool med_lo = (__gmpz_cmp(tL, tR) <= 0);
    __gmpz_mul(tL, am, D); __gmpz_mul(tR, U, qmin);
    bool med_hi = (__gmpz_cmp(tL, tR) <= 0);

    std::string qstr = to_dec(qmin);
    SHA256 sha; sha.init(); sha.update(qstr.data(), qstr.size());
    std::string digest = sha.hex();

    printf("N=%llu | p_{N+1}=%llu | A:%.2fs B:%.2fs HGCD:%.2fs | digits=%zu | det:%d lo:%d hi:%d med:%d | %s...%s | sha256=%s\n",
           (unsigned long long)N, (unsigned long long)p_next_A, dtA, dtB, dtCF,
           qstr.size(), det_ok, lo_ok, hi_ok, (med_lo && med_hi),
           qstr.substr(0, 20).c_str(), qstr.substr(qstr.size() - 20).c_str(),
           digest.substr(0, 16).c_str());
    fflush(stdout);

    if (dump_path) {
        FILE *fp = fopen(dump_path, "w");
        fprintf(fp, "{\n");
        fprintf(fp, "  \"N\": %llu,\n", (unsigned long long)N);
        fprintf(fp, "  \"p_N_plus_1\": %llu,\n", (unsigned long long)p_next_A);
        fprintf(fp, "  \"q_min_digits\": %zu,\n", qstr.size());
        fprintf(fp, "  \"q_min_head20\": \"%s\",\n", qstr.substr(0, 20).c_str());
        fprintf(fp, "  \"q_min_tail20\": \"%s\",\n", qstr.substr(qstr.size() - 20).c_str());
        fprintf(fp, "  \"q_min_sha256\": \"%s\",\n", digest.c_str());
        fprintf(fp, "  \"a1\": \"%s\",\n", to_dec(a1).c_str());
        fprintf(fp, "  \"b1\": \"%s\",\n", to_dec(b1).c_str());
        fprintf(fp, "  \"a2\": \"%s\",\n", to_dec(a2).c_str());
        fprintf(fp, "  \"b2\": \"%s\"\n", to_dec(b2).c_str());
        fprintf(fp, "}\n");
        fclose(fp);
    }
    return (det_ok && lo_ok && hi_ok && med_lo && med_hi) ? 0 : 1;
}
