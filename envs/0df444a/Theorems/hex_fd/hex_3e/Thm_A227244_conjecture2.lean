-- Prove2me | Theorems.hex_fd.hex_3e.Thm_A227244_conjecture2
-- name    : A227244.conjecture2
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T13:09:44.075943+00:00
-- url     : https://prove2.me/theorems/fd3e5f72-41d8-58b5-a5ca-b0fc3a2dbde6
-- title:
--   Wu's Conjecture 2 for OEIS A227244: $a(220n+8) = 47$
-- statement:
--   For $k \ge 0$ let $G_k = (2^{2^k}+1)\,2^{2^{2^k}}-1$ and let $a(k)$ be its least prime factor (OEIS A227244). For every $n \ge 0$, $a(220n+8) = 47$.
--
--   **Formalization Note** The least prime factor is `Nat.minFac`, which for a number at least 2 is its smallest prime divisor.
--
--   Source: OEIS [A227244](https://oeis.org/A227244), $a(k)$ = smallest prime factor of $G_k = (2^{2^k}+1)\,2^{2^{2^k}}-1$; Conjectures 1 to 4 there (Chai Wah Wu, 10 July 2026) state $a(20n+16) = 101$, $a(220n+8) = 47$, $a(72n+32) = 149$ when $72n+32$ is not covered by Conjectures 1 and 2, and $a(168n+43) = 59$ when $n \not\equiv 26 \pmod{55}$. Proof by Rasmus Østergaard, with assistance from ChatGPT: a finite certificate over every odd divisor $3 \le d \le 149$, evaluated by the Lean kernel (`decide +kernel`, no `native_decide`). This is not the first proof: H. Ma and W. Zhang's preprint (Zenodo, doi:10.5281/zenodo.24410622, November 2026) gives the same exact values, including the excluded classes.
-- source:
--   Chai Wah Wu, Conjectures 1-4 in OEIS A227244 (Jul 10 2026), https://oeis.org/A227244

import Mathlib.Data.Nat.Prime.Basic

theorem A227244.conjecture2 (n : ℕ) :
    ((2 ^ (2 ^ (220 * n + 8)) + 1) * 2 ^ (2 ^ (2 ^ (220 * n + 8))) - 1 : ℕ).minFac = 47 := by sorry
