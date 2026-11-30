-- Prove2me | Theorems.hex_df.hex_46.Thm_Auto_aux_nonWhitneyCorrection_fourierPlane_formula
-- name    : Auto.aux_nonWhitneyCorrection_fourierPlane_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:58:56.401131+00:00
-- url     : https://prove2.me/theorems/df467529-454e-4f17-bea6-5270db12cb59
-- title:
--   Auto: aux non Whitney Correction fourier Plane formula
-- statement:
--   The Auto construction uses the aux non Whitney Correction fourier Plane formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3017-L3047
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3017-L3047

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

theorem Auto.aux_nonWhitneyCorrection_fourierPlane_formula
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ)
    (j : ℤ) (xi eta : ℝ) :
    aux_fourierPlane (aux_nonWhitneyCorrection phi0 phi1 a j) (xi, eta) =
      aux_fourierReal (fun x => aux_windowRescale phi0 (a (j - 1)) x -
        aux_windowRescale phi1 (a j) x) xi *
        aux_fourierReal (fun x => aux_windowRescale phi0 (a (j - 1)) x -
          aux_windowRescale phi1 (a j) x) eta +
      aux_fourierReal (aux_windowRescale phi0 (a j)) xi *
        aux_fourierReal (aux_windowRescale phi0 (a j)) eta -
      aux_fourierReal (aux_windowRescale phi0 (a (j - 1))) xi *
        aux_fourierReal (aux_windowRescale phi0 (a (j - 1))) eta := by sorry
