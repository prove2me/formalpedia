-- Prove2me | Theorems.hex_f5.hex_00.Thm_GlobalTheory_AdelicParseval_hasSum_sq_integral
-- name    : GlobalTheory.AdelicParseval.hasSum_sq_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:08:24.898576+00:00
-- url     : https://prove2.me/theorems/f500300b-4260-5b3b-93f2-0bec29012189
-- title:
--   Adelic Parseval: has Sum sq integral
-- statement:
--   The Adelic Parseval construction uses the has Sum sq integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParsevalContinuousPeriodicAdelicRationalQuotient.lean#L44-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParsevalContinuousPeriodicAdelicRationalQuotient.lean#L44-L114

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_d2.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetIntegralFundamentalDomainEqMassMulAverage
import Definitions.hex_6c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageTranslateInvariant
import Definitions.hex_68.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodicEqZeroOfFourierCoefficientsZero
import Definitions.hex_cc.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParsevalContinuousPeriodicAdelicRationalQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.AdelicParseval

theorem GlobalTheory.AdelicParseval.hasSum_sq_integral {X A : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [DecidableEq A] (m : Measure X) [IsFiniteMeasure m]
    (e : A → C(X, ℂ)) (h1 : ∃ a, e a = 1) (hmul : ∀ a b, ∃ c, e c = e a * e b) (hstar : ∀ a, ∃ c, e c = star (e a))
    (hsep : ∀ x y, x ≠ y → ∃ a, e a x ≠ e a y)
    (horth : ∀ a b, ∫ x, (starRingEnd ℂ) (e a x) * e b x ∂m = if a = b then 1 else 0) (φ : C(X, ℂ)) :
    HasSum (fun a => ‖∫ x, (starRingEnd ℂ) (e a x) * φ x ∂m‖ ^ 2) (∫ x, ‖φ x‖ ^ 2 ∂m) := by sorry
