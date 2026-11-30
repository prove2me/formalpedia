-- Prove2me | Theorems.hex_fd.hex_ee.Thm_GlobalTheory_LoopC_GramSize_last_block
-- name    : GlobalTheory.LoopC.GramSize.last_block
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:36:54.555595+00:00
-- url     : https://prove2.me/theorems/fdee479c-0f64-5171-bd3b-3aadd52e194f
-- title:
--   Gram Size: last block
-- statement:
--   The Gram Size construction uses the last block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsGramRepresentativeSizeLeHHSq.lean#L102-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsGramRepresentativeSizeLeHHSq.lean#L102-L130

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_c0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGramRepresentativeSizeLeHHSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.GramSize
variable {K : Type} [Field K] {N n : ℕ}

theorem GlobalTheory.LoopC.GramSize.last_block (bs : List (K × ℕ)) (h : ∀ b ∈ bs, b.1 ≠ 0 ∧ 1 ≤ b.2) (hne : bs ≠ []) :
    ∃ (l : ℕ) (t : K), l < (bs.map Prod.snd).sum ∧ t ≠ 0 ∧ (∀ i j, i < l → l ≤ j → ptEntry bs i j = 0) ∧
      ∀ i j, l ≤ i → l ≤ j → i + j + 1 = (bs.map Prod.snd).sum + l → ptEntry bs i j = t := by sorry
