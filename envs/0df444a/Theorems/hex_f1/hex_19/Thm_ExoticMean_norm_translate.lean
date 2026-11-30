-- Prove2me | Theorems.hex_f1.hex_19.Thm_ExoticMean_norm_translate
-- name    : ExoticMean.norm_translate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:43.226714+00:00
-- url     : https://prove2.me/theorems/f119ffd2-13f6-542a-81d4-93f6ebdadb93
-- title:
--   Exotic Mean: norm translate
-- statement:
--   The Exotic Mean construction uses the norm translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L170-L171
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L170-L171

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

theorem ExoticMean.norm_translate (a : ℝ) (f : LinftyPer) : ‖translate a f‖ = ‖f‖ := by sorry
