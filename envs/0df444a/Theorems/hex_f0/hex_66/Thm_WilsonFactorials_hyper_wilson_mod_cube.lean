-- Prove2me | Theorems.hex_f0.hex_66.Thm_WilsonFactorials_hyper_wilson_mod_cube
-- name    : WilsonFactorials.hyper_wilson_mod_cube
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T07:16:28.76079+00:00
-- url     : https://prove2.me/theorems/f0661ffa-f806-524e-8429-fc894d6da727
-- title:
--   A hyperfactorial criterion for Wilson primes modulo $p^3$
-- statement:
--   Let $H(n)=\prod_{k=1}^n k^k$ be the hyperfactorial. Write $W_p=((p-1)!+1)/p$ for the Wilson quotient. For every odd prime $p$,
--   $$(1+2p)H(p-1)^4\equiv 1-2p^2W_p\pmod{p^3}.$$
--   In particular, $p$ is a Wilson prime precisely when
--   $$(1+2p)H(p-1)^4\equiv 1\pmod{p^3}.$$
-- source:
--   Independent derivation and AI-assisted Lean formalization. Related result modulo p only: C. Aebi and G. Cairns, Wilson Theorems for Double-, Hyper-, Sub- and Super-factorials (2013), Theorem 5, p. 7, https://arxiv.org/abs/1302.3676. No priority claim.

import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Definitions.hex_fd.hex_26.Def_WilsonFactorials

theorem WilsonFactorials.hyper_wilson_mod_cube (p : ℕ) (hp : p.Prime) (ho : 2 < p) :
    let H := WilsonFactorials.hyperFactorial (p - 1)
    let W := ((p - 1).factorial + 1) / p
    ((1 + 2 * (p : ℤ)) * (H : ℤ)^4 ≡ 1 - 2 * (p : ℤ)^2 * W [ZMOD (p : ℤ)^3]) ∧
    (p^2 ∣ (p - 1).factorial + 1 ↔ (1 + 2*p) * H^4 ≡ 1 [MOD p^3]) := by sorry
