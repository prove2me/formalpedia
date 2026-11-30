-- Prove2me | Theorems.hex_e8.hex_bb.Thm_lower_eigenvalues_card_le
-- name    : lower_eigenvalues_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:16.52651+00:00
-- url     : https://prove2.me/theorems/e8bbc119-208a-5164-8c70-e2715e6524a8
-- title:
--   lower eigenvalues card le: lower eigenvalues card le
-- statement:
--   At each time `t ∈ [0, b]`, an admissible positive unitary path
--   has at most `B/π` eigenvalues, counted with multiplicity, in the open lower semicircle
--   `{e^{iθ} : π < θ < 2π}`, where `B = ∫₀ᵇ tr L(s) ds`: for any orthonormal family of `p`
--   eigenvectors of `U(t)` with eigenvalues `e^{iθ_j}`, `π < θ_j < 2π`, we have `π p ≤ B`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6527-L6630
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6527-L6630

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem lower_eigenvalues_card_le {b : ℝ} {U : ℝ → E →L[ℂ] E} (hU : IsAdmissiblePath b U)
    {t : ℝ} (ht : t ∈ Icc 0 b) {p : ℕ} (u : Fin p → E) (hu : Orthonormal ℂ u)
    (θ : Fin p → ℝ) (hθ : ∀ j, θ j ∈ Ioo Real.pi (2 * Real.pi))
    (heig : ∀ j, U t (u j) = exp (θ j * I) • u j) :
    ENNReal.ofReal (Real.pi * p) ≤ ∫⁻ s in Icc 0 b, posTrace (generator U b s) := by sorry
