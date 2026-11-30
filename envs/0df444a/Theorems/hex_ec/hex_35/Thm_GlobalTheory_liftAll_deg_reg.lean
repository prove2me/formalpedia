-- Prove2me | Theorems.hex_ec.hex_35.Thm_GlobalTheory_liftAll_deg_reg
-- name    : GlobalTheory.liftAll_deg_reg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:03:05.249996+00:00
-- url     : https://prove2.me/theorems/ec35a04c-2fde-57ea-bc3b-dbcf43a0c906
-- title:
--   Global Theory: lift All deg reg
-- statement:
--   The Global Theory construction uses the lift All deg reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFormalGermOpenAffine.lean#L10-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFormalGermOpenAffine.lean#L10-L41

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLDegRegStatement
import Definitions.hex_f1.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularPairLiftToPrimePowerField
import Definitions.hex_b1.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGermOpenAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory

theorem GlobalTheory.liftAll_deg_reg : ∀ (q l : ℕ) (L : List (ℕ × ℕ)), 2 ≤ q → l.Prime → (∀ p ∈ L, 0 < p.1 ∧ Reg q p.1 p.2) →
    deg (liftAll q l L) = deg L ∧ ∀ p ∈ liftAll q l L, 0 < p.1 ∧ Reg (q ^ l) p.1 p.2 := by sorry
