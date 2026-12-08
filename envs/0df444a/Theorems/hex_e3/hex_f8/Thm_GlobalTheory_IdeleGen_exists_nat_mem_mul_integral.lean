-- Prove2me | Theorems.hex_e3.hex_f8.Thm_GlobalTheory_IdeleGen_exists_nat_mem_mul_integral
-- name    : GlobalTheory.IdeleGen.exists_nat_mem_mul_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T02:54:09.640425+00:00
-- url     : https://prove2.me/theorems/e3f8d769-efb6-5d29-a43a-e51b2dcb5189
-- title:
--   Idele Gen: exists nat mem mul integral
-- statement:
--   The Idele Gen construction uses the exists nat mem mul integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FractionalIdealGeneratedByOneAlmostEverywhere.lean#L7-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FractionalIdealGeneratedByOneAlmostEverywhere.lean#L7-L54

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_a8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealGeneratedByOneAlmostEverywhere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.IdeleGen

theorem GlobalTheory.IdeleGen.exists_nat_mem_mul_integral {E : Type} [Field E] [NumberField E]
    (I : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (hI : I ≠ 0) :
    ∃ N : ℕ, N ≠ 0 ∧ (N : E) ∈ I ∧ ∀ b ∈ I, ∃ o : 𝓞 E, (N : E) * b = (o : E) := by sorry
