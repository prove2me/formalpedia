-- Prove2me | Theorems.hex_fc.hex_1a.Thm_Formalism_MainNotions_TestSideWords_memAtLe_mono
-- name    : Formalism.MainNotions.TestSideWords.memAtLe_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T18:07:37.312886+00:00
-- url     : https://prove2.me/theorems/fc1a3e79-13a1-5951-bb77-d473aabe1a1b
-- title:
--   Test Side Words: mem At Le mono
-- statement:
--   The Test Side Words construction uses the mem At Le mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/MemAtDZeroIff.lean#L98-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/MemAtDZeroIff.lean#L98-L128

import Definitions.hex_eb.hex_49.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemRed
import Definitions.hex_55.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemAtDZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting
variable (p : ℕ) {n' r K m : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] (hk : m + 1 = r + K) (Fr : Frames n' r) (deg : Fin n' → ℕ) (Y : ℝ) (N₁ G' cP : ℕ)

theorem Formalism.MainNotions.TestSideWords.memAtLe_mono (sc sL sc' sL' : ℝ) (loss loss' : ℤ → ℕ → ℝ)
    (hch : ∀ (jz : ℤ) (u : ℕ), u ≤ (Fr.LLset jz).card →
      sc * (sl p Fr deg Y (r + K) jz (posU Fr (Fr.LLset jz).card jz u) : ℝ) + loss jz u ≤
        sc' * (sl p Fr deg Y (r + K) jz (posU Fr (Fr.LLset jz).card jz u) : ℝ) + loss' jz u)
    (hl : ∀ (jz : ℤ) (u : ℕ), (Fr.LLset jz).card < u → u < (Fr.LLset jz).card + r →
      sL * (sl p Fr deg Y (r + K) jz (posU Fr (Fr.LLset jz).card jz u) : ℝ) + loss jz u ≤
        sL' * (sl p Fr deg Y (r + K) jz (posU Fr (Fr.LLset jz).card jz u) : ℝ) + loss' jz u)
    (F : MvPolynomial (TV n' (m + 1)) (KK O)) (hF : MemAtLe sc sL loss p O hk Fr deg Y N₁ G' cP F) :
    MemAtLe sc' sL' loss' p O hk Fr deg Y N₁ G' cP F := by sorry
