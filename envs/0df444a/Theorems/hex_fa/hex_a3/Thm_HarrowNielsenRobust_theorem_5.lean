-- Prove2me | Theorems.hex_fa.hex_a3.Thm_HarrowNielsenRobust_theorem_5
-- name    : HarrowNielsenRobust.theorem_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:48.213477+00:00
-- url     : https://prove2.me/theorems/faa3ee52-a80f-538b-8e2e-997e30d6ef0a
-- title:
--   Theorem 5 (corrected: Eq. (78) needs the factor $d_Ad_B$) — $R_g(U)=R_s(U)=R(\rho(U))=(\sum_ju_j)^2/(d_Ad_B)-1$ for unitary-proportional Schmidt operators; optimal LOCC noise
-- statement:
--   Let $U$ be a unitary on $A\otimes B$ ($\dim A=d_A$, $\dim B=d_B$) with an operator-Schmidt decomposition $U=\sum_{j=1}^r u_jA_j\otimes B_j$ (Eq. (76)): $u_j\ge0$, $\operatorname{tr}(A_j^\dagger A_k)=\operatorname{tr}(B_j^\dagger B_k)=\delta_{jk}$, and $A_jA_j^\dagger=I/d_A$, $B_jB_j^\dagger=I/d_B$ for every $j$ (all $A_j$, $B_j$ proportional to unitaries). Then
--   $$R_g(U)=R_s(U)=R(\rho(U))=\frac{(\sum_ju_j)^2}{d_Ad_B}-1\qquad(77)$$
--   ($R(\rho(U))$ for the $R_AA:BR_B$ cut). Moreover, if $S:=\sum_{k\ne l}u_ku_l>0$, the operation $\mathcal F(\rho)=\frac{d_Ad_B}{S}\sum_{k\ne l}u_ku_l(A_k\otimes B_l)\rho(A_k\otimes B_l)^\dagger$ of Eq. (78) (normalized) is a trace-preserving quantum operation, is separable, equals the mixture $\sum_{k\ne l}\frac{u_ku_l}{S}\,\mathrm{Ad}\big((\sqrt{d_A}A_k)\otimes(\sqrt{d_B}B_l)\big)$ of the product unitaries $(\sqrt{d_A}A_k)\otimes(\sqrt{d_B}B_l)$ (so it is implementable by local operations and classical communication), and $U+R(\rho(U))\mathcal F$ is separable.
--
--   Differences from the source:
--   - correction: F(ρ) ≡ Σ_{k≠l} u_k u_l (A_k⊗B_l)ρ(A_k⊗B_l)† / Σ_{k≠l} u_k u_l (Eq. (78)) is trace-preserving → F = (d_A d_B / Σ_{k≠l} u_k u_l) Σ_{k≠l} u_k u_l Ad(A_k⊗B_l) (noise78); reason: as printed tr F(ρ) = tr ρ/(d_A d_B) because A_k†A_k = I/d_A and B_l†B_l = I/d_B (e.g. U = (I⊗I + iX⊗X)/√2 gives F(I) = I/4), so it is not trace-preserving; the proof needs ρ(F) = σ_{ρ(U)} of Eq. (80), which forces the coefficient d_A d_B u_k u_l / Σ_{k≠l} u_k u_l (σ_ψ of Eq. (42) with ψ_k = u_k/√(d_A d_B) and |k⟩ = √d_A (I⊗A_k)|α⟩)
--   - encoding: clauses about F of Eq. (78), stated for every U of the theorem → stated under Σ_{k≠l} u_k u_l > 0; reason: if U has one nonzero Schmidt coefficient (a product unitary) Eq. (78) is 0/0 and R(ρ(U)) = 0; the condition only excludes this undefined case
--   - generalization: "F can be implemented by local operations and classical communication" → F equals Σ_{k≠l} (u_k u_l/S) Ad((√d_A A_k)⊗(√d_B B_l)) and every √d_A A_k, √d_B B_l is unitary; reason: a random product unitary is implementable by LOCC (shared randomness, local unitaries); the explicit mixture implies the paper's clause
--   - generalization: a Schmidt decomposition (76) (orthonormal operator bases) → any finite family u_j ≥ 0 with Hilbert–Schmidt orthonormal (not necessarily complete) families A_j, B_j and U = Σ_j u_j A_j ⊗ B_j; reason: a Schmidt decomposition is such a family; terms with u_j = 0 may be dropped or kept
--   - encoding: systems A, B of dimensions d_A, d_B ≥ 1 (p. 2) → finite nonempty index types a, b with d_A = card a, d_B = card b; reason: every finite-dimensional system is ℂ^n for a finite basis; nonemptiness is the standing assumption d ≥ 1 (excludes only the degenerate zero-dimensional case)
--   - encoding: robustness = smallest t ≥ 0 (min), +∞ if none (pp. 7, 9) → infimum in ℝ≥0∞ over t : ℝ≥0, ⊤ for the empty set; reason: the separable cone is closed, so the infimum is attained whenever finite; same values
--   - encoding: U + R(ρ(U)) F → adU U + (robState (choi (adU U))).toReal • noise78 u A B; reason: R(ρ(U)) is finite by the first clause, so the real value is the paper's number
-- source:
--   arXiv:quant-ph/0301108v1, Theorem 5, p. 12

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness
import Definitions.hex_9c.hex_be.Def_HarrowNielsenRobust_Gates

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Theorem 5, arXiv:quant-ph/0301108v1, p. 12 (with Eq. (78) normalized). Let `U` be a unitary on
`A ⊗ B` with an operator-Schmidt decomposition `U = ∑_j u_j A_j ⊗ B_j` (`u_j ≥ 0`, `{A_j}`, `{B_j}`
orthonormal for the Hilbert–Schmidt inner product) in which `A_j A_j† = I/d_A` and
`B_j B_j† = I/d_B`. Then `R_g(U) = R_s(U) = R(ρ(U)) = (∑_j u_j)²/(d_A d_B) − 1`. Moreover, when
`∑_{k≠l} u_k u_l > 0` (`U` is not a product), the operation
`F = d_A d_B ∑_{k≠l} u_k u_l Ad(A_k ⊗ B_l) / ∑_{k≠l} u_k u_l` of Eq. (78) is trace-preserving and
completely positive, separable, a probabilistic mixture of the product unitaries
`(√d_A A_k) ⊗ (√d_B B_l)` (so implementable by LOCC), and `U + R(ρ(U)) F` is separable. -/
theorem theorem_5 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b]
    (U : Matrix (a × b) (a × b) ℂ) (hU : U ∈ Matrix.unitaryGroup (a × b) ℂ)
    {r : ℕ} (u : Fin r → ℝ) (A : Fin r → Matrix a a ℂ) (B : Fin r → Matrix b b ℂ)
    (hu : ∀ j, 0 ≤ u j)
    (hAon : ∀ j k, ((A j)ᴴ * A k).trace = if j = k then 1 else 0)
    (hBon : ∀ j k, ((B j)ᴴ * B k).trace = if j = k then 1 else 0)
    (hAu : ∀ j, A j * (A j)ᴴ = (1 / (Fintype.card a : ℂ)) • (1 : Matrix a a ℂ))
    (hBu : ∀ j, B j * (B j)ᴴ = (1 / (Fintype.card b : ℂ)) • (1 : Matrix b b ℂ))
    (hdec : U = ∑ j, ((u j : ℝ) : ℂ) • (A j ⊗ₖ B j)) :
    globalRob (adU U) = sepRob (adU U) ∧
    sepRob (adU U) = robState (choi (adU U)) ∧
    robState (choi (adU U)) =
      ENNReal.ofReal ((∑ j, u j) ^ 2 / ((Fintype.card a : ℝ) * Fintype.card b) - 1) ∧
    (0 < ∑ k, ∑ l with l ≠ k, u k * u l →
      IsChannel (noise78 u A B) ∧
      IsSeparableOp (noise78 u A B) ∧
      (noise78 u A B = ∑ k, ∑ l with l ≠ k,
          ((u k * u l / ∑ k', ∑ l' with l' ≠ k', u k' * u l' : ℝ) : ℂ) •
            adU ((((Real.sqrt (Fintype.card a) : ℝ) : ℂ) • A k) ⊗ₖ
              (((Real.sqrt (Fintype.card b) : ℝ) : ℂ) • B l)) ∧
        ∀ k l, (((Real.sqrt (Fintype.card a) : ℝ) : ℂ) • A k) ∈ Matrix.unitaryGroup a ℂ ∧
          (((Real.sqrt (Fintype.card b) : ℝ) : ℂ) • B l) ∈ Matrix.unitaryGroup b ℂ) ∧
      IsSeparableOp (adU U + (((robState (choi (adU U))).toReal : ℝ) : ℂ) • noise78 u A B)) := by sorry

end HarrowNielsenRobust
