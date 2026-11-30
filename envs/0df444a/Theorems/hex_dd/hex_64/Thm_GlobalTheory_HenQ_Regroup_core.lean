-- Prove2me | Theorems.hex_dd.hex_64.Thm_GlobalTheory_HenQ_Regroup_core
-- name    : GlobalTheory.HenQ.Regroup.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:05:01.234961+00:00
-- url     : https://prove2.me/theorems/dd64c322-9b8e-5587-a110-26ea42b0e44e
-- title:
--   Regroup: core
-- statement:
--   The Regroup construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvOneSubBound.lean#L322-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvOneSubBound.lean#L322-L377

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

theorem GlobalTheory.HenQ.Regroup.core (E : Type) [Field E] [NumberField E] (hE : Module.finrank ℚ E = 2)
    (SQ : Set (HeightOneSpectrum (𝓞 ℚ))) (SE : Set (HeightOneSpectrum (𝓞 E)))
    (BQ : HeightOneSpectrum (𝓞 ℚ) → Multiset ℂ) (BE : HeightOneSpectrum (𝓞 E) → Multiset ℂ) (c₀ : ℝ) (r : ℕ)
    (hSE : ∀ w : HeightOneSpectrum (𝓞 E), w ∈ SE ↔ w.under (𝓞 ℚ) ∈ SQ)
    (hBE : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ SE → Multiset.card (BE w) ≤ r ∧
      ∀ b ∈ BE w, ‖b‖ ≤ (Ideal.absNorm w.asIdeal : ℝ) ^ c₀)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ SE →
      (Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 ℚ)).asIdeal ∧ ∃ w' : HeightOneSpectrum (𝓞 E), w' ≠ w ∧
        w'.under (𝓞 ℚ) = w.under (𝓞 ℚ) ∧ BQ (w.under (𝓞 ℚ)) = BE w + BE w') ∨
      (Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 ℚ)).asIdeal ^ 2 ∧ ∃ B' : Multiset ℂ,
        BE w = B'.map (· ^ 2) ∧ BQ (w.under (𝓞 ℚ)) = B' + B'.map Neg.neg))
    (s : ℂ) (hs : c₀ + 1 < s.re) : eulerL ℚ BQ SQ s = eulerL E BE SE s := by sorry
