-- Prove2me | Theorems.hex_e6.hex_1b.Thm_GlobalTheory_Shin_HcUnit_inPar_zero
-- name    : GlobalTheory.Shin.HcUnit.inPar_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:07:10.357821+00:00
-- url     : https://prove2.me/theorems/e61b559e-8a5c-44d9-af4b-d01348706de8
-- title:
--   Hc Unit: in Par zero
-- statement:
--   The Hc Unit construction uses the in Par zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLOneLeftRightUnit.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLOneLeftRightUnit.lean#L32-L33

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fe.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLOneLeftRightUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcUnit
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]

theorem GlobalTheory.Shin.HcUnit.inPar_zero {n : ℕ} (x : GL (Fin n) F) : InPar 0 x := by sorry
