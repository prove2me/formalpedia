-- Prove2me | Theorems.hex_ea.hex_4d.Thm_GlobalTheory_iteratedFDeriv_apply_eq_foldr_fderiv
-- name    : GlobalTheory.iteratedFDeriv_apply_eq_foldr_fderiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:22:34.362614+00:00
-- url     : https://prove2.me/theorems/ea4dc7ef-bba6-5196-a890-160606edb52b
-- title:
--   Global Theory: iterated FDeriv apply eq foldr fderiv
-- statement:
--   The Global Theory construction uses the iterated FDeriv apply eq foldr fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedFDerivApplyEqFoldrDirectionalFderiv.lean#L10-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedFDerivApplyEqFoldrDirectionalFderiv.lean#L10-L29

import Mathlib
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_75.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivApplyEqFoldrDirectionalFderiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped Classical
open GlobalTheory

theorem GlobalTheory.iteratedFDeriv_apply_eq_foldr_fderiv :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g →
    ∀ (j : ℕ) (m : Fin j → E) (x : E),
      iteratedFDeriv ℝ j g x m = (List.ofFn m).foldr (fun v g' => fun z => fderiv ℝ g' z v) g x := by sorry
