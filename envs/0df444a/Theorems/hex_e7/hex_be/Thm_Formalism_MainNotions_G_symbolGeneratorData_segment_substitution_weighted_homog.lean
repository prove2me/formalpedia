-- Prove2me | Theorems.hex_e7.hex_be.Thm_Formalism_MainNotions_G_symbolGeneratorData_segment_substitution_weighted_homog
-- name    : Formalism.MainNotions.G.symbolGeneratorData.segment_substitution_weighted_homog
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:40:01.597648+00:00
-- url     : https://prove2.me/theorems/e7beb74c-adb2-4948-80e5-b1d5471b4fac
-- title:
--   symbol Generator Data: segment substitution weighted homog
-- statement:
--   The symbol Generator Data construction uses the segment substitution weighted homog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L197-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L197-L221

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ) (p : ℕ)
variable (K : ℕ)
variable (O : Type) [CommRing O]

theorem Formalism.MainNotions.G.symbolGeneratorData.segment_substitution_weighted_homog (hn : Even n') (Y : MvPolynomial (Fin (Mj F j) × Fin (r + K)) O) (o : ℕ)
    (hY : IsWeightedHomogeneous (symWt (r := r) (K := K) (LLs F j).toLetters (omL F j p)) Y o) :
    IsWeightedHomogeneous (normalVariableWeight n' (r + K) r) (phSeg O K p F j (plnm F j O K Y)) o := by sorry
