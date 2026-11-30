-- Prove2me | Theorems.hex_f0.hex_ad.Thm_GlobalTheory_StripGrp_one_mem
-- name    : GlobalTheory.StripGrp.one_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:25:05.264452+00:00
-- url     : https://prove2.me/theorems/f0addf50-c04d-4b5e-95fb-ba9ca967d41b
-- title:
--   Strip Grp: one mem
-- statement:
--   The Strip Grp construction uses the one mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompactSubgroupSmoothCharacterDatumMonotone.lean#L66-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompactSubgroupSmoothCharacterDatumMonotone.lean#L66-L72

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

theorem GlobalTheory.StripGrp.one_mem : (1 : GL (Fin n) k) ∈ strip ψ r ϖ m := by sorry
