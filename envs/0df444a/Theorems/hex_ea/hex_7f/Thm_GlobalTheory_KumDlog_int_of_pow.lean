-- Prove2me | Theorems.hex_ea.hex_7f.Thm_GlobalTheory_KumDlog_int_of_pow
-- name    : GlobalTheory.KumDlog.int_of_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:41:49.479879+00:00
-- url     : https://prove2.me/theorems/ea7fbc1a-783d-4d02-b349-1585b286f191
-- title:
--   Kum Dlog: int of pow
-- statement:
--   The Kum Dlog construction uses the int of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerTowerQqPowLevelEqQ.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerTowerQqPowLevelEqQ.lean#L73-L74

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KumDlog
open GlobalTheory.K5
variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.KumDlog.int_of_pow {x : Ω} {k : ℕ} (hk : 0 < k) (hx : IsInt p (x ^ k)) : IsInt p x := by sorry
