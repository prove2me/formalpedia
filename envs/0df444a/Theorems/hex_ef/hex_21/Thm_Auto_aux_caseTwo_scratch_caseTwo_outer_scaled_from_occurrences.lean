-- Prove2me | Theorems.hex_ef.hex_21.Thm_Auto_aux_caseTwo_scratch_caseTwo_outer_scaled_from_occurrences
-- name    : Auto.aux_caseTwo.scratch_caseTwo_outer_scaled_from_occurrences
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:49:20.468133+00:00
-- url     : https://prove2.me/theorems/ef216d8c-538b-522e-a4bb-906506ec79ca
-- title:
--   aux case Two: scratch case Two outer scaled from occurrences
-- statement:
--   The source-ready finite package assembly after the Case-2 integration-by-parts
--   representation has been established.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9387-L9416
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9387-L9416

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo

theorem Auto.aux_caseTwo.scratch_caseTwo_outer_scaled_from_occurrences {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (v : RealPlane)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelDerivativeGaussianBound γ i P)
    (R : ℝ → ℝ) (D : ℝ) (S : (SequencePair × Fin 2) → ℝ)
    (hrep : nMultiplier γ hkn ι i j v = ∫ p : ℝ,
      R p * aux_diagonalDerivative (hMultiplier γ i j) (v.1 - p, v.2 - p))
    (hint : ∀ q ∈ P, Integrable (fun p : ℝ =>
      |R p| * (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p))))
    (hD : 0 ≤ D)
    (hocc : ∀ q ∈ P,
      (∫ p : ℝ, |R p| * (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p))) ≤ D * S q) :
    |nMultiplier γ hkn ι i j v| ≤
      C_hKernelDerivativeEstimateGaussianDomination * D * (P.map S).sum := by sorry
