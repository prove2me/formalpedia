-- Prove2me | Theorems.hex_e6.hex_ea.Thm_GlobalTheory_ImSymmChTwo_chTwo_im_eq_zero_of_contDiffAt
-- name    : GlobalTheory.ImSymmChTwo.chTwo_im_eq_zero_of_contDiffAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:00:16.263467+00:00
-- url     : https://prove2.me/theorems/e6ea1ffe-4e98-42ee-b7a6-916ba27ce391
-- title:
--   Im Symm Ch Two: ch Two im eq zero of cont Diff At
-- statement:
--   The Im Symm Ch Two construction uses the ch Two im eq zero of cont Diff At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoImaginaryPartSymmetricZero.lean#L28-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoImaginaryPartSymmetricZero.lean#L28-L58

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_52.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtTwoOfDifferentiableOnOpenStatement
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoImaginaryPartSymmetricZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.ImSymmChTwo
open Complex ComplexConjugate

theorem GlobalTheory.ImSymmChTwo.chTwo_im_eq_zero_of_contDiffAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {g : ℕ} {Z : E → Matrix (Fin g) (Fin g) ℂ} {w : E}
    (hC : ∀ i k, ContDiffAt ℂ 2 (fun x => Z x i k) w) (hS : ∀ᶠ x in 𝓝 w, (Z x).IsSymm)
    (hu : IsUnit ((Z w).map fun c => ((c.im : ℝ) : ℂ)).det) (ξ₁ η₁ ξ₂ η₂ : E) :
    chTwo (fun x => (Z x).map fun c => ((c.im : ℝ) : ℂ)) w ξ₁ η₁ ξ₂ η₂ = 0 := by sorry
