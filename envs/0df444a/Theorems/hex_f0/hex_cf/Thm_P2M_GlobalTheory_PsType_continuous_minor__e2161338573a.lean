-- Prove2me | Theorems.hex_f0.hex_cf.Thm_P2M_GlobalTheory_PsType_continuous_minor__e2161338573a
-- name    : P2M_GlobalTheory_PsType_continuous_minor__e2161338573a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:29:50.610454+00:00
-- url     : https://prove2.me/theorems/f0cfc688-eb26-5b14-8dea-cdd05b4156d5
-- title:
--   P2 M Global Theory Ps Type continuous minor  e2161338573a: P2 M Global Theory Ps Type continuous minor  e2161338573a
-- statement:
--   The P2 M Global Theory Ps Type continuous minor  e2161338573a construction uses the P2 M Global Theory Ps Type continuous minor  e2161338573a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeCharacterEqOneNearOne.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeCharacterEqOneNearOne.lean#L22-L24

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_80.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTrivialOnUnitsModConductorUnitCharacterValuePr
import Definitions.hex_65.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterEqOneNearOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
open GlobalTheory GlobalTheory.PsType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_PsType_continuous_minor__e2161338573a {n : ℕ} (m : Fin n) : Continuous fun g : GL (Fin n) k => minor g m := by sorry

alias «GlobalTheory».«PsType».«continuous_minor'» := P2M_GlobalTheory_PsType_continuous_minor__e2161338573a
