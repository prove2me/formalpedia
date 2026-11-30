-- Prove2me | Theorems.hex_f8.hex_7c.Thm_ExoticMean_constant_separation
-- name    : ExoticMean.constant_separation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:49.619412+00:00
-- url     : https://prove2.me/theorems/f87ce573-7287-5da7-983c-8825835f1026
-- title:
--   Exotic Mean: constant separation
-- statement:
--   The Exotic Mean construction uses the constant separation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L252-L269
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L252-L269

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

theorem ExoticMean.constant_separation (c : ℝ) (v : LinftyPer)
    (hv : v ∈ vanishingOnDenseOpen) : |c| ≤ ‖c • one + v‖ := by sorry
