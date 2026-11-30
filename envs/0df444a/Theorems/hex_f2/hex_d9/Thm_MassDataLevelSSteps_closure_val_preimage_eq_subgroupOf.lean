-- Prove2me | Theorems.hex_f2.hex_d9.Thm_MassDataLevelSSteps_closure_val_preimage_eq_subgroupOf
-- name    : MassDataLevelSSteps.closure_val_preimage_eq_subgroupOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:52:54.247426+00:00
-- url     : https://prove2.me/theorems/f2d97d23-2e4e-5935-9f9d-61f7c2cb1f91
-- title:
--   Mass Data Level SSteps: closure val preimage eq subgroup Of
-- statement:
--   The Mass Data Level SSteps construction uses the closure val preimage eq subgroup Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LocLevi.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LocLevi.lean#L38-L41

import Mathlib
import Definitions.hex_67.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_ConjugateLevelLeMaximalCompact
import Definitions.hex_e8.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LocLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge

theorem MassDataLevelSSteps.closure_val_preimage_eq_subgroupOf {G : Type*} [Group G] (S V : Subgroup G) :
    Subgroup.closure (Subtype.val ⁻¹' (V : Set G) : Set S) = V.subgroupOf S := by sorry
