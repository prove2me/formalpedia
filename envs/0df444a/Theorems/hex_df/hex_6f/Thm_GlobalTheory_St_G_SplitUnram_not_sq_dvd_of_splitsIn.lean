-- Prove2me | Theorems.hex_df.hex_6f.Thm_GlobalTheory_St_G_SplitUnram_not_sq_dvd_of_splitsIn
-- name    : GlobalTheory.St.G.SplitUnram.not_sq_dvd_of_splitsIn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:19:27.862894+00:00
-- url     : https://prove2.me/theorems/df6f5a3c-5e5e-5fa5-a9ee-2b774457392c
-- title:
--   Split Unram: not sq dvd of splits In
-- statement:
--   The Split Unram construction uses the not sq dvd of splits In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NotSqDvdOfRationalPrimeSplitsCompletely.lean#L9-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NotSqDvdOfRationalPrimeSplitsCompletely.lean#L9-L29

import Mathlib
import Definitions.hex_63.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryDatumLevelPrimeSplitDegreeGramFacts
import Definitions.hex_7a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardAdditiveCharacterLocalNeOneSplitPrime
import Definitions.hex_da.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NotSqDvdOfRationalPrimeSplitsCompletely
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.SplitUnram

theorem GlobalTheory.St.G.SplitUnram.not_sq_dvd_of_splitsIn : ∀ (E : Type) [Field E] [NumberField E] (T : ℕ), T.Prime → GlobalTheory.St.G.SplitsIn E T →
    ∀ w : HeightOneSpectrum (𝓞 E), (T : 𝓞 E) ∈ w.asIdeal → ¬ w.asIdeal ^ 2 ∣ Ideal.span {(T : 𝓞 E)} := by sorry
