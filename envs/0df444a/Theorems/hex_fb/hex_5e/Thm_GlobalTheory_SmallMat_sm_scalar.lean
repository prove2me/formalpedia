-- Prove2me | Theorems.hex_fb.hex_5e.Thm_GlobalTheory_SmallMat_sm_scalar
-- name    : GlobalTheory.SmallMat.sm_scalar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T10:52:19.161728+00:00
-- url     : https://prove2.me/theorems/fb5e4006-5487-5d0b-9971-70761258dfc4
-- title:
--   Small Mat: sm scalar
-- statement:
--   The Small Mat construction uses the sm scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormNatCastLeOne.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormNatCastLeOne.lean#L44-L48

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLeOne
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.ConjugateSelfDual
open scoped Matrix
open GlobalTheory GlobalTheory.SmallMat
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.SmallMat.sm_scalar {ε : ℝ} {a : Qbar l} (ha : ‖a‖ ≤ ε) (hε : 0 ≤ ε) : Sm ε (a • (1 : Matrix (Fin 2) (Fin 2) (Qbar l))) := by sorry
