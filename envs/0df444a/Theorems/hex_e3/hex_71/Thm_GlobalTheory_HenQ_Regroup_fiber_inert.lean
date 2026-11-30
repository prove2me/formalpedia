-- Prove2me | Theorems.hex_e3.hex_71.Thm_GlobalTheory_HenQ_Regroup_fiber_inert
-- name    : GlobalTheory.HenQ.Regroup.fiber_inert
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:05:01.036848+00:00
-- url     : https://prove2.me/theorems/e371ad28-6f91-5f04-8f67-171a2734561d
-- title:
--   Regroup: fiber inert
-- statement:
--   The Regroup construction uses the fiber inert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvOneSubBound.lean#L141-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvOneSubBound.lean#L141-L176

import Mathlib
import Definitions.hex_e2.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaPair
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_e4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvOneSubBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.HenQ
noncomputable section
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.Regroup
open IsDedekindDomain NumberField

theorem GlobalTheory.HenQ.Regroup.fiber_inert (E : Type) [Field E] [NumberField E]
    (hE : Module.finrank ℚ E = (2 : ℕ))
    (w v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E))
    (hN : (Ideal.absNorm : Ideal (NumberField.RingOfIntegers E) → ℕ) w.asIdeal =
        (Ideal.absNorm : Ideal (NumberField.RingOfIntegers ℚ) → ℕ)
            (IsDedekindDomain.HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) w).asIdeal ^
          (2 : ℕ))
    (hv : IsDedekindDomain.HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) v =
        IsDedekindDomain.HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) w) :
    v = w := by sorry
