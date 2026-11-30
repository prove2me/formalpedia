-- Prove2me | Theorems.hex_f6.hex_9e.Thm_GlobalTheory_SqrtNegRam_not_isUnramifiedAt_of_sq_eq_neg
-- name    : GlobalTheory.SqrtNegRam.not_isUnramifiedAt_of_sq_eq_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:19:11.040963+00:00
-- url     : https://prove2.me/theorems/f69ecf68-6a8a-4307-aa96-7595314e0b3b
-- title:
--   Sqrt Neg Ram: not is Unramified At of sq eq neg
-- statement:
--   The Sqrt Neg Ram construction uses the not is Unramified At of sq eq neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NotIsUnramifiedAtOfSqEqNegPrime.lean#L7-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NotIsUnramifiedAtOfSqEqNegPrime.lean#L7-L39

import Mathlib
import Definitions.hex_91.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotSqMulUnit
import Definitions.hex_88.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotIsUnramifiedAtOfSqEqNegPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.SqrtNegRam

theorem GlobalTheory.SqrtNegRam.not_isUnramifiedAt_of_sq_eq_neg :
    ∀ (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] (p : ℕ), p.Prime →
      ¬ (p : ℤ) ∣ discr E → ∀ δ : K, δ ^ 2 = -(p : K) → ∀ w : HeightOneSpectrum (𝓞 K),
        (p : 𝓞 K) ∈ w.asIdeal → ¬ Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal := by sorry
