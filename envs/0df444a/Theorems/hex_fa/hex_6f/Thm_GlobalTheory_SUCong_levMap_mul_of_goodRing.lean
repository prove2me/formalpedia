-- Prove2me | Theorems.hex_fa.hex_6f.Thm_GlobalTheory_SUCong_levMap_mul_of_goodRing
-- name    : GlobalTheory.SUCong.levMap_mul_of_goodRing
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:09:06.409332+00:00
-- url     : https://prove2.me/theorems/fa6fa1a3-4d5b-5ab6-ae43-244a7ab7dee1
-- title:
--   SUCong: lev Map mul of good Ring
-- statement:
--   The SUCong construction uses the lev Map mul of good Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapAdditive.lean#L8-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapAdditive.lean#L8-L67

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_38.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCong

theorem GlobalTheory.SUCong.levMap_mul_of_goodRing {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
    (S : Subring A) (σ : A →+* A) (H : Matrix n n A) (ϖ : A) (q k : ℕ) :
    GoodRing S σ ϖ q → 1 ≤ k → ∀ (g h : GL n A), g ∈ congSU S σ H ϖ k → h ∈ congSU S σ H ϖ k →
    levMap S ϖ k ((g * h : GL n A) : Matrix n n A) =
      levMap S ϖ k (g : Matrix n n A) + levMap S ϖ k (h : Matrix n n A) := by sorry
