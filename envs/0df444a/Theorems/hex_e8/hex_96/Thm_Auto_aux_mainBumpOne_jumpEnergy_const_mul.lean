-- Prove2me | Theorems.hex_e8.hex_96.Thm_Auto_aux_mainBumpOne_jumpEnergy_const_mul
-- name    : Auto.aux_mainBumpOne_jumpEnergy_const_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:06:03.700515+00:00
-- url     : https://prove2.me/theorems/e896140a-0aca-5997-98ad-7ebad4cd945e
-- title:
--   Auto: aux main Bump One jump Energy const mul
-- statement:
--   The Auto construction uses the aux main Bump One jump Energy const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3420-L3467
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3420-L3467

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_mainBumpOne_jumpEnergy_const_mul {n : ℕ} (c : ℝ) (hc : 0 ≤ c)
    (chi : ℝ → ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (J : ℕ) (t : aux_scaleChain J) :
    aux_jumpEnergy (fun x => c * chi x) f J t =
      ENNReal.ofReal (c ^ 2) * aux_jumpEnergy chi f J t := by sorry
