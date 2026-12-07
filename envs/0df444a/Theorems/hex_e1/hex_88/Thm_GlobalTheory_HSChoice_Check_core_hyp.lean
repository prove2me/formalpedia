-- Prove2me | Theorems.hex_e1.hex_88.Thm_GlobalTheory_HSChoice_Check_core_hyp
-- name    : GlobalTheory.HSChoice.Check.core_hyp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:50:07.971613+00:00
-- url     : https://prove2.me/theorems/e1889f22-bbc8-5e8a-a7bd-28f50185f0b1
-- title:
--   Check: core hyp
-- statement:
--   The Check construction uses the core hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/JoinCastSucc.lean#L155-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/JoinCastSucc.lean#L155-L167

import Mathlib
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory.ChowHt GlobalTheory.Adelic
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.HSChoice
open GlobalTheory.HSChoice.Check

theorem GlobalTheory.HSChoice.Check.core_hyp : ∃ h Θ : ℝ, ShortLat (1 : Matrix (Fin 2) (Fin 2) ℚ) (fun _ => 1) 1 ∧ IsMultiHomogeneous (fun _ => 1) (det2 ℚ) ∧
    ShearInv (D := 1) (det2 ℚ) ∧ LastNonzero (D := 1) (det2 ℚ) ∧
    (((1 : ℕ) : ℝ) + 1) * (1 : ℕ) * h = formHeight 1 (1 : Matrix (Fin 2) (Fin 2) ℚ) (fun _ => 1) (det2 ℚ) ∧
    ((2 : ℕ) : ℝ) * (1 : ℕ) * (1 : ℕ) * (2 + |h| + Real.log 1) ≤ Θ ∧
    (X (0, 0) : MvPolynomial (Fin 1 × Fin 2) ℚ) ≠ 0 ∧
    (((X (0, 0) : MvPolynomial (Fin 1 × Fin 2) ℚ).totalDegree : ℕ) : ℝ) ≤ Θ ^ 3 := by sorry
