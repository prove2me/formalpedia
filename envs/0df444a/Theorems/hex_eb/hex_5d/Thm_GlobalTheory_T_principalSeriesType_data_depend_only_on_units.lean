-- Prove2me | Theorems.hex_eb.hex_5d.Thm_GlobalTheory_T_principalSeriesType_data_depend_only_on_units
-- name    : GlobalTheory.T.principalSeriesType_data_depend_only_on_units
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:47:51.316049+00:00
-- url     : https://prove2.me/theorems/eb5da60d-daa8-5398-ae98-326913a65755
-- title:
--   T: principal Series Type data depend only on units
-- statement:
--   The T construction uses the principal Series Type data depend only on units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeDataDependOnlyOnUnitsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeDataDependOnlyOnUnitsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_38.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeDataDependOnlyOnUnits
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeDataDependOnlyOnUnitsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.principalSeriesType_data_depend_only_on_units : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ ω : Fin n → kˣ →* ℂˣ), Agree ψ ω → grp ψ = grp ω ∧ theta ψ = theta ω ∧ (Ordered ψ → Ordered ω) ∧ ∀ r, Cut ψ r → Cut ω r := by sorry
