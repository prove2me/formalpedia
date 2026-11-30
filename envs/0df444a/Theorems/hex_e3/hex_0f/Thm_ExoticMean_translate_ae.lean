-- Prove2me | Theorems.hex_e3.hex_0f.Thm_ExoticMean_translate_ae
-- name    : ExoticMean.translate_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:17:14.862567+00:00
-- url     : https://prove2.me/theorems/e30f31d6-325d-53b3-9367-7255947f3cbf
-- title:
--   Exotic Mean: translate ae
-- statement:
--   The Exotic Mean construction uses the translate ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L159-L161
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L159-L161

module
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open ExoticMean
attribute [local instance] ExoticMean._p2m_local_instance_bcec75bb9a_47

theorem ExoticMean.translate_ae (a : ℝ) (f : LinftyPer) :
    ⇑((translate a f).val) =ᵐ[volume] fun r => f.val (r - a) := by sorry
