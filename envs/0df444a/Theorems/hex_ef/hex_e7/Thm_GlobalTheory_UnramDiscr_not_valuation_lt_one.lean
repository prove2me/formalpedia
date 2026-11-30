-- Prove2me | Theorems.hex_ef.hex_e7.Thm_GlobalTheory_UnramDiscr_not_valuation_lt_one
-- name    : GlobalTheory.UnramDiscr.not_valuation_lt_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:17:12.280395+00:00
-- url     : https://prove2.me/theorems/efe7603c-c175-4b84-8504-7bc6894704b3
-- title:
--   Unram Discr: not valuation lt one
-- statement:
--   The Unram Discr construction uses the not valuation lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IneLeFixingSubgroup.lean#L60-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IneLeFixingSubgroup.lean#L60-L78

import Mathlib
import Definitions.hex_03.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_ScaledValuations_ValuationApplyLtOneIff
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IneLeFixingSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.UnramDiscr

theorem GlobalTheory.UnramDiscr.not_valuation_lt_one {Ω : Type*} [Field Ω] (A : ValuationSubring Ω) {q : ℕ}
    (hq : q.Prime) (hA : A.valuation (q : Ω) < 1) {d : ℤ} (hd : ¬ (q : ℤ) ∣ d) :
    ¬ A.valuation (d : Ω) < 1 := by sorry
