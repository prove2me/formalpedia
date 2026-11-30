-- Prove2me | Theorems.hex_f4.hex_ba.Thm_Auto_aux_phiThreeBC_rescale_integrable
-- name    : Auto.aux_phiThreeBC.rescale_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:03:46.926641+00:00
-- url     : https://prove2.me/theorems/f4bacb93-6cc6-58bc-93cd-6633bc582849
-- title:
--   aux phi Three BC: rescale integrable
-- statement:
--   The aux phi Three BC construction uses the rescale integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2459-L2463
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2459-L2463

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThreeBC
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal

theorem Auto.aux_phiThreeBC.rescale_integrable (f : SchwartzMap ℝ ℝ) (t : ℝ)
    (ht : 0 < t) :
    Integrable (aux_realRescaled t (fun x ↦ f x)) := by sorry
