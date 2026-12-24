# Erdős Problem #251 — 60.2-Million-Digit Certified Farey Denominator Lower Bound for $\sum_{n \ge 1} p_n / 2^n$

## Overview

[Erdős Problem #251](https://www.erdosproblems.com/251) asks whether
$$S = \sum_{n=1}^{\infty} \frac{p_n}{2^n} = 3.67464396601132877899\ldots \quad (\text{OEIS A098990})$$
is irrational, where $p_n$ is the $n$-th prime.

### Prior Baselines

- **Erdős Problem a Day working report (July 2026):** Certified $q > 10^{10{,}003}$ at $N = 66{,}500$.
- **Prior record (`backlands420/erdos-251-denominator-15M-digits`, Dec 2026):** Certified $q > 10^{15{,}051{,}491}$ (`15,051,492` digits, `SHA-256[:16] = e46539cf9d468d6e`) at $N = 10^8$.

### Main Result (4x Frontier Extension to 60,205,991 Digits)

> **Theorem (Certified Finite Denominator Bound):** If $S = \sum_{n \ge 1} p_n / 2^n = A / B$ in lowest terms, then
> $$B \ge q_{\min}(I_{4 \times 10^8}) > 4.8400275455408843773 \times 10^{60{,}205{,}990} > 10^{60{,}205{,}990}$$
> (a **60,205,991-digit** denominator lower bound, **4x** the prior 15,051,492-digit record).

We reproduce **all five** published baseline rungs ($N = 66{,}500, 10^6, 10^7, 3 \times 10^7, 10^8$) to the exact SHA-256 hex digest, and extend the certified Farey-parent ladder to $N = 2 \times 10^8$, $3 \times 10^8$, and $4 \times 10^8$:

| $N$ | $p_{N+1}$ | Digits of $q_{\min}(I_N)$ | Head 20 … Tail 20 | `SHA-256[:16]` | HGCD Time | Status |
| ---: | ---: | ---: | :---: | :---: | ---: | :---: |
| $66{,}500$ | $834{,}571$ | $10{,}004$ | `71364913553098073984…37645606155679084776` | `7d0683df3dcc22ad` | $0.01\text{ s}$ | Baseline match |
| $10^6$ | $15{,}485{,}867$ | $150{,}509$ | `76198913700563698562…29369979034124135108` | `9d4ab3952bce1b78` | $0.21\text{ s}$ | Baseline match |
| $10^7$ | $179{,}424{,}691$ | $1{,}505{,}144$ | `20019878748853043185…81044115554363078397` | `f979a5e49ced8015` | $4.23\text{ s}$ | Baseline match |
| $3 \times 10^7$ | $573{,}259{,}433$ | $4{,}515{,}443$ | `15077367962989700539…84562237727878060399` | `46c5d8fb9c5a77fb` | $11.53\text{ s}$ | Baseline match |
| $10^8$ | $2{,}038{,}074{,}751$ | $15{,}051{,}492$ | `26204659555456582807…55584022850942085101` | `e46539cf9d468d6e` | $32.54\text{ s}$ | Baseline match |
| **$2 \times 10^8$** | **$4{,}222{,}234{,}763$** | **$30{,}102{,}992$** | `12937494171809864169…09361635529919735886` | `86798e9b4541017b` | $74.58\text{ s}$ | **New frontier** |
| **$3 \times 10^8$** | **$6{,}461{,}335{,}171$** | **$45{,}154{,}492$** | `10179094319792451493…79034583551786016651` | `acfb821ad8722854` | $121.89\text{ s}$ | **New frontier** |
| **$4 \times 10^8$** | **$8{,}736{,}028{,}073$** | **$60{,}205{,}991$** | `48400275455408843773…24646784445330365564` | `1022a9ec6ce52226` | $181.17\text{ s}$ | **New frontier** |

## Enclosure & Self-Certifying Farey Framework

Using the exact same enclosure $I_N$ as the July 2026 working report and `backlands420`:
For $N \ge 6$, let $A_N = \sum_{n=1}^N p_n \cdot 2^{N - n}$ and $C_N = 2(N^2 + 4N + 6)$. By Rosser–Schoenfeld (1962), $p_k < 2k^2$ for all $k \ge 6$, so
$$\frac{2 A_N + p_{N+1}}{2^{N+1}} < S < \frac{2 A_N + 2 C_N}{2^{N+1}}.$$
The Farey parents $(a_1, b_1)$ and $(a_2, b_2)$ self-certify $q_{\min}(I_N) = b_1 + b_2$ via four exact integer checks (independent of how they were computed):
1. $a_2 b_1 - a_1 b_2 = 1$ (`det:1`),
2. $a_1 \cdot 2^{N+1} < b_1 \cdot (2 A_N + p_{N+1})$ (`lo:1`),
3. $b_2 \cdot (2 A_N + 2 C_N) < a_2 \cdot 2^{N+1}$ (`hi:1`),
4. $(b_1 + b_2)(2 A_N + p_{N+1}) \le (a_1 + a_2) 2^{N+1} \le (b_1 + b_2)(2 A_N + 2 C_N)$ (`med:1`).

## Dual Independent Verification

- **Dual Prime Sieves + Limb Accumulators (`src/solve251.cpp`):**
  - *Implementation A:* Odd-only bit-packed segmented Eratosthenes sieve (256 KB blocks) streaming $p_1, \dots, p_{N+1}$ into 64-bit limbs ($A_N$).
  - *Implementation B:* Independent mod-30 wheel segmented sieve (8 bits per 30 integers, 1.96M integer blocks) independently accumulating $B_N$.
  - Both implementations must agree **bit-for-bit** ($A_N = B_N$ and $p_{N+1}^A = p_{N+1}^B$) before Schönhage–Möller Half-GCD computes and exact-GMP self-certifies $(a_1, b_1, a_2, b_2)$. At $N = 4 \times 10^8$, Impl A (`11.40 s`) and Impl B (`5.99 s`) agree across all $400{,}000{,}001$ primes and all $400{,}000{,}000+$ bits of $A_N$.
- **Fast Stdlib Deterministic Verifier (`verify.py`, `< 2 s`):**
  ```sh
  python3 verify.py
  python3 verify.py --self-test
  ```
  Independently verifies OEIS A098990 decimal digits, Rosser–Schoenfeld $p_k < 2k^2$ up to $10^6+1$, small-$N$ brute force, and full exact arbitrary-precision Farey-parent certificates (`data/cert_66500.json`, `data/cert_1m.json`) from scratch in pure Python stdlib, plus negative-control `--self-test` (`CONTROL_OK`, 3 planted faults rejected with `VIOLATION:`, exit code `10`).

## Scope & Honest Limitations

This repository establishes a certified 60,205,991-digit finite lower bound on any rational denominator of $\sum p_n / 2^n$ (4x the prior 15M-digit record). No finite enclosure computation of this type can prove irrationality; Erdős Problem #251 remains open.
