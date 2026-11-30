-- Prove2me | Theorems.hex_e3.hex_ec.Thm_GlobalTheory_FinGL_Bruhat_mul_mono
-- name    : GlobalTheory.FinGL.Bruhat.mul_mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:06:43.743901+00:00
-- url     : https://prove2.me/theorems/e3ec5435-4806-444a-8043-6f7c20535891
-- title:
--   Bruhat: mul mono
-- statement:
--   The Bruhat construction uses the mul mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsColReduced.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsColReduced.lean#L18-L20

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinGL Formalism.L2.DIV Module
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Bruhat
variable {F : Type} [Field F] {n : ℕ}

theorem GlobalTheory.FinGL.Bruhat.mul_mono (A : Matrix (Fin n) (Fin n) F) (m : Equiv.Perm (Fin n) × (Fin n → Fˣ)) (a c : Fin n) :
    (A * mono m) a c = A a (m.1 c) * m.2 c := by sorry
