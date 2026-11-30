-- Prove2me | Theorems.hex_fe.hex_51.Thm_GlobalTheory_T_principalSeriesCongruenceSubgroup_isOpen_isCompact
-- name    : GlobalTheory.T.principalSeriesCongruenceSubgroup_isOpen_isCompact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:33:42.754456+00:00
-- url     : https://prove2.me/theorems/fe51ba31-d45a-5bdb-849c-0a4115a6f744
-- title:
--   T: principal Series Congruence Subgroup is Open is Compact
-- statement:
--   The T construction uses the principal Series Congruence Subgroup is Open is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesCongruenceSubgroupIsOpenIsCompactStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesCongruenceSubgroupIsOpenIsCompactStatement.lean#L6-L7

import Mathlib
import Definitions.hex_92.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesCongruenceSubgroupIsOpenIsCompact
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_a3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesCongruenceSubgroupIsOpenIsCompactStatement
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

theorem GlobalTheory.T.principalSeriesCongruenceSubgroup_isOpen_isCompact : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ), (∀ i, IsSmoothChar (ψ i)) → IsOpen (grp ψ) ∧ IsCompact (grp ψ) := by sorry
