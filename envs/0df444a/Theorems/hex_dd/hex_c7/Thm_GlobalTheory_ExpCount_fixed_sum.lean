-- Prove2me | Theorems.hex_dd.hex_c7.Thm_GlobalTheory_ExpCount_fixed_sum
-- name    : GlobalTheory.ExpCount.fixed_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:08:37.800068+00:00
-- url     : https://prove2.me/theorems/ddc71e57-a1ea-4342-9c3e-87755dee3237
-- title:
--   Exp Count: fixed sum
-- statement:
--   The Exp Count construction uses the fixed sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardExponentTuplesModEqOneOfPrimeNotDvd.lean#L71-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardExponentTuplesModEqOneOfPrimeNotDvd.lean#L71-L85

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_34.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardExponentTuplesModEqOneOfPrimeNotDvd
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
open GlobalTheory GlobalTheory.ExpCount

theorem GlobalTheory.ExpCount.fixed_sum (M l' m : ℕ) (Q : ZMod M) (hl : (l' + 1).Prime) (hlm : ¬ (l' + 1) ∣ m) (hm : 0 < m)
    (hQ : Q ^ ((l' + 1) * m) = 1)
    (h : ZMod (l' + 1) → ZMod ((l' + 1) * m)) (hfix : ∀ r, h (r - m) + m = h r) :
    ∑ r, Q ^ (h r).val = Q ^ (h 0).val * ∑ i ∈ Finset.range (l' + 1), Q ^ (m * i) := by sorry
