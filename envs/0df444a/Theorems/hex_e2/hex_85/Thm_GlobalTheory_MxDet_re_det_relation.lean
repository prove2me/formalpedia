-- Prove2me | Theorems.hex_e2.hex_85.Thm_GlobalTheory_MxDet_re_det_relation
-- name    : GlobalTheory.MxDet.re_det_relation
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T12:16:39.787902+00:00
-- url     : https://prove2.me/theorems/e2859512-2d71-424b-aad9-5105b8795ac7
-- title:
--   Mx Det: re det relation
-- statement:
--   The Mx Det construction uses the re det relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReDetRelation.lean#L55-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReDetRelation.lean#L55-L68

import Mathlib
import Definitions.hex_5d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReDetRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial

theorem GlobalTheory.MxDet.re_det_relation : ∀ (ι J : Type) [Fintype ι] [Fintype J] (e : ℕ) (a : J → ℝ) (n : J → ι → ℝ), ∑ j, MvPolynomial.C (a j) * (∑ i, MvPolynomial.C (n j i) * MvPolynomial.X i : MvPolynomial ι ℝ) ^ e = 0 → ∀ H : ι → Matrix (Fin e) (Fin e) ℂ, ∑ j, a j * (∑ i, (n j i : ℂ) • H i).det.re = 0 := by sorry
