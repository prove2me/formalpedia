-- Prove2me | Theorems.hex_fb.hex_cd.Thm_MassDataLevelSSteps_relIndex_traces
-- name    : MassDataLevelSSteps.relIndex_traces
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:53:51.960212+00:00
-- url     : https://prove2.me/theorems/fbcd8aa5-6243-53e7-b582-10047d3c53ed
-- title:
--   Mass Data Level SSteps: rel Index traces
-- statement:
--   The Mass Data Level SSteps construction uses the rel Index traces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LocLevi.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LocLevi.lean#L43-L47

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

theorem MassDataLevelSSteps.relIndex_traces {G : Type*} [Group G] (S U K : Subgroup G) :
    (Subgroup.closure (Subtype.val ⁻¹' (U : Set G) : Set S)).relIndex
      (Subgroup.closure (Subtype.val ⁻¹' (K : Set G) : Set S)) = U.relIndex (K ⊓ S) := by sorry
