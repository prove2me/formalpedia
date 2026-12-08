-- Prove2me | Theorems.hex_dc.hex_12.Thm_HarrowNielsenRobust_eq_43
-- name    : HarrowNielsenRobust.eq_43
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:21.213672+00:00
-- url     : https://prove2.me/theorems/dc12096f-9c0e-55f4-8d28-52c5aedb9510
-- title:
--   Eq. (43) — $R_g(\psi)=R(\psi)=(\sum_j\psi_j)^2-1$ for pure states
-- statement:
--   For every pure state $\psi$ of $A\otimes B$ with Schmidt coefficients $\psi_j$,
--   $$R_g(\psi)=R(\psi)=\Big(\sum_j\psi_j\Big)^2-1.\qquad(43)$$
--
--   Differences from the source:
--   - encoding: pure state ψ with Schmidt coefficients ψ_j → unit vector ψ : a × b → ℂ, the projector proj ψ, schmidt ψ j = sorted singular values of the coefficient matrix, summed over j < d_A; reason: the Schmidt coefficients are the singular values of the coefficient matrix; at most d_A are nonzero
--   - encoding: systems A, B of dimensions d_A, d_B ≥ 1 (p. 2) → finite nonempty index types a, b with d_A = card a, d_B = card b; reason: every finite-dimensional system is ℂ^n for a finite basis; nonemptiness is the standing assumption d ≥ 1 (excludes only the degenerate zero-dimensional case)
--   - encoding: robustness = smallest t ≥ 0 (min), +∞ if none (pp. 7, 9) → infimum in ℝ≥0∞ over t : ℝ≥0, ⊤ for the empty set; reason: the separable cone is closed, so the infimum is attained whenever finite; same values
-- source:
--   arXiv:quant-ph/0301108v1, Eq. (43), p. 8

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Eq. (43), arXiv:quant-ph/0301108v1, p. 8. For every pure state `ψ` of `A ⊗ B` with Schmidt
coefficients `ψ_j`, `R_g(ψ) = R(ψ) = (∑_j ψ_j)² − 1`. -/
theorem eq_43 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (ψ : a × b → ℂ) (hψ : IsUnitVec ψ) :
    globalRobState (proj ψ) = robState (proj ψ) ∧
    robState (proj ψ) =
      ENNReal.ofReal ((∑ j ∈ Finset.range (Fintype.card a), schmidt ψ j) ^ 2 - 1) := by sorry

end HarrowNielsenRobust
