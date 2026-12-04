-- Prove2me | Theorems.hex_f0.hex_11.Thm_GlobalTheory_WhitBump_Shear_sub_one_vanish
-- name    : GlobalTheory.WhitBump.Shear.sub_one_vanish
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:10:05.508756+00:00
-- url     : https://prove2.me/theorems/f011bb56-7a16-5758-9641-3d860589a5ec
-- title:
--   Shear: sub one vanish
-- statement:
--   The Shear construction uses the sub one vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentTranslationMeasurePreserving.lean#L65-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentTranslationMeasurePreserving.lean#L65-L84

import Mathlib
import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_79.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentTranslationMeasurePreserving
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.WhitBump GlobalTheory.WhitBump.Shear
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.WhitBump.Shear.sub_one_vanish {u : Matrix (Fin n) (Fin n) (Cinf E)} (hl : ∀ i j, j < i → u i j = 0) (hd : ∀ i, u i i = 1)
    (c : ℕ) (t : Vp E n) (ht : ∀ p : Idx n, p.1.2.val < c → t p = 0) :
    ∀ p : Idx n, p.1.2.val < c + 1 → ((lin u - 1) t) p = 0 := by sorry
