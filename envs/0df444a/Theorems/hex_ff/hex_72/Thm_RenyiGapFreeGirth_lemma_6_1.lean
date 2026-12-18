-- Prove2me | Theorems.hex_ff.hex_72.Thm_RenyiGapFreeGirth_lemma_6_1
-- name    : RenyiGapFreeGirth.lemma_6_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:35.266891+00:00
-- url     : https://prove2.me/theorems/ff72674c-a730-5c89-9435-a724be20d349
-- title:
--   Lemma 6.1 (A spherical quadratic penalty): $R_2\succeq0$ and $\pm T_x\preceq C(I_n+R_2)$
-- statement:
--   Let $X_1,\dots,X_d\in M_n(\mathbb C)$ be Hermitian, $d\ge3$, $T_x=\sum_ax_aX_a$, and $m\ge1$ an integer. Suppose $B,C>0$ and $u>1$ satisfy $\frac{127C}{128B}\ge\frac{u+u^{-1}}2$ and $u^{2m}\ge4$ (115). Then $R_2=\alpha\int T_m(T_x/B)^2\,d\sigma_d(x)$, $\alpha=2^{4d+3}u^{-2m}$, is positive semidefinite and $-C(I_n+R_2)\preceq T_x\preceq C(I_n+R_2)$ for every $x\in\mathbb R^d$ with $\|x\|_2=1$.
--
--   Differences from the source:
--   - encoding: M_n(C) → matrices over any finite index type ι; reason: relabelling of the basis
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Lemma 6.1, p. 29

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_a7.hex_be.Def_RenyiGapFreeGirth_Filter

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Lemma 6.1 (A spherical quadratic penalty)**, arXiv:2610.06533v1, p. 29.
Let `X₁, …, X_d ∈ M_n(ℂ)` be Hermitian, `d ≥ 3`, `T_x = ∑_a x_a X_a`, and `m ≥ 1` an integer.
Suppose `B, C > 0` and `u > 1` satisfy `127C/(128B) ≥ (u + u^{−1})/2` and `u^{2m} ≥ 4` (115).
Then `R₂ = α ∫ T_m(T_x/B)² dσ_d(x)`, `α = 2^{4d+3}u^{−2m}`, is positive semidefinite and
`±T_x ⪯ C(Iₙ + R₂)` for every unit `x ∈ ℝ^d`. -/
theorem lemma_6_1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℕ) (hd : 3 ≤ d) (X : Fin d → Matrix ι ι ℂ) (hX : ∀ a, (X a).IsHermitian)
    (m : ℕ) (hm : 1 ≤ m) (B C u : ℝ) (hB : 0 < B) (hC : 0 < C) (hu : 1 < u)
    (h115a : (u + u⁻¹) / 2 ≤ 127 * C / (128 * B)) (h115b : 4 ≤ u ^ (2 * m)) :
    let Tx : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ := fun x => ∑ a, (x.ofLp a : ℂ) • X a
    let α : ℝ := 2 ^ (4 * d + 3) * (u ^ (2 * m))⁻¹
    let R2 : Matrix ι ι ℂ := (α : ℂ) • sphereAvg (ι := Fin d) fun x =>
      (Polynomial.aeval (((B : ℂ))⁻¹ • Tx x) (Polynomial.Chebyshev.T ℂ (m : ℤ))) ^ 2
    R2.PosSemidef ∧
      ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 →
        LoewnerLE (-((C : ℂ) • (1 + R2))) (Tx x) ∧ LoewnerLE (Tx x) ((C : ℂ) • (1 + R2)) := by sorry

end RenyiGapFreeGirth
