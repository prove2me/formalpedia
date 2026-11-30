-- Prove2me | Theorems.hex_dc.hex_ca.Thm_Auto_aux_whitneyM3_frequency_support
-- name    : Auto.aux_whitneyM3_frequency_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:26.988137+00:00
-- url     : https://prove2.me/theorems/dcca9c3c-4f11-5311-8174-dc1ad9b85a4b
-- title:
--   Auto: aux whitney M3 frequency support
-- statement:
--   The Auto construction uses the aux whitney M3 frequency support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4506-L4596
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4506-L4596

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_whitneyM3_frequency_support
    (a : ℤ → ℝ) (ha : SpacedSequence a)
    (hgap : ∀ j : ℤ, (2 : ℝ) ^ 11 * a (j - 1) ≤ a j)
    (phi0 phi1 psi : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (Psi : WhitneyKernelData)
    (hpsi : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 6))
    (j : ℤ) :
    Function.support (aux_planeFourier (fun v =>
      aux_planeRescale (a j) Psi.kernel v -
        (2 * tensorSquare (fun x =>
            aux_windowRescale phi0 ((2 : ℝ) ^ (-5 : ℤ) * a j) x -
              aux_windowRescale phi1 ((2 : ℝ) ^ (5 : ℤ) * a j) x) v -
          tensorSquare (aux_windowRescale psi (a j)) v))) ⊆
      {z : EuclideanSpace ℝ (Fin 2) |
        |z 0 + z 1| ≤ (2 : ℝ)⁻¹ * (a (j - 1))⁻¹} := by sorry
