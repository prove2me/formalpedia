-- Prove2me | Theorems.hex_ee.hex_75.Thm_GlobalTheory_StripGrp_isClosed_triv
-- name    : GlobalTheory.StripGrp.isClosed_triv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:25:48.099974+00:00
-- url     : https://prove2.me/theorems/ee75507c-29ee-4e65-8bb1-bb7c6df217a9
-- title:
--   Strip Grp: is Closed triv
-- statement:
--   The Strip Grp construction uses the is Closed triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompactSubgroupSmoothCharacterDatumMonotone.lean#L127-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompactSubgroupSmoothCharacterDatumMonotone.lean#L127-L135

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_3d.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactModStabilizer
import Definitions.hex_76.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactSubgroupSmoothCharacterDatumMonotone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
noncomputable section
open GlobalTheory GlobalTheory.StripGrp
variable {k : Type} [Field k] [ValuativeRel k]
variable {n : ℕ}
variable {ψ : Fin n → kˣ →* ℂˣ} {r : ℕ} {ϖ : k} {m : ℕ}
variable [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.StripGrp.isClosed_triv (χ : kˣ →* ℂˣ) : IsClosed {x : k | Triv χ x} := by sorry
