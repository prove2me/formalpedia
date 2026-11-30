-- Prove2me | Theorems.hex_e7.hex_81.Thm_ExoticMean_Counterexample_scalar_form_of_representation
-- name    : ExoticMean.Counterexample.scalar_form_of_representation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:20:19.327444+00:00
-- url     : https://prove2.me/theorems/e7815639-1bdd-592c-94fc-e5d6ad46ac27
-- title:
--   Counterexample: scalar form of representation
-- statement:
--   The Counterexample construction uses the scalar form of representation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L313-L331
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L313-L331

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Definitions.hex_41.hex_15.Def_ALCS_Examples_NoRepresentation
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open ExoticMean ExoticMean.Counterexample
attribute [local instance] ExoticMean.Counterexample._p2m_local_instance_df173129e1_47
open Periodization

theorem ExoticMean.Counterexample.scalar_form_of_representation (S : ScalarSystem)
    (hT : ∀ t, S.T t = ContinuousLinearMap.id ℝ ℝ)
    (h : HasIntegralRepresentation S) :
    ∃ b : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ u : Input,
      S.Φ t u = b * ∫ s in Ioc (0 : ℝ) t, u s := by sorry
