-- Prove2me | Theorems.hex_e9.hex_c6.Thm_Auto_aux_caseTwo_scratch_caseTwo_u1_kernelBracket_of_package
-- name    : Auto.aux_caseTwo.scratch_caseTwo_u1_kernelBracket_of_package
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:27:07.280064+00:00
-- url     : https://prove2.me/theorems/e9c64845-a4d2-4116-b9be-f25ef7816ef1
-- title:
--   aux case Two: scratch case Two u1 kernel Bracket of package
-- statement:
--   The aux case Two construction uses the scratch case Two u1 kernel Bracket of package property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9951-L9977
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9951-L9977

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

theorem Auto.aux_caseTwo.scratch_caseTwo_u1_kernelBracket_of_package {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (ι : MultiplierIndex γ)
    (j : ℤ) (hnegative : ι.1.1 < 0)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelDerivativeGaussianBound γ i P)
    (q : SequencePair × Fin 2) (hqmem : q ∈ P) (hqu : q.2 = 1)
    (w0 w1 lambda : ℝ)
    (hlambda : lambda = (2 : ℝ) ^ (ι.1.1 + 1) *
      γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) :
    (∫ p : ℝ, scaledBracketBump 2 lambda p *
      aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p)) ≤
      4 * C_twoBumpEstimate 2 2 *
        scaledBracketBump 2 (q.1 0 j)
          (W q.2 (w0 - w1, w0 + w1)).1 *
        scaledBracketBump 2 (q.1 1 j)
          (W q.2 (w0 - w1, w0 + w1)).2 := by sorry
