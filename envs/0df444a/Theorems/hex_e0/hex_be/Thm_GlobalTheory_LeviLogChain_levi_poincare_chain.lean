-- Prove2me | Theorems.hex_e0.hex_be.Thm_GlobalTheory_LeviLogChain_levi_poincare_chain
-- name    : GlobalTheory.LeviLogChain.levi_poincare_chain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:43:49.076179+00:00
-- url     : https://prove2.me/theorems/e0be5664-bc9b-5fef-80ed-b476bb1e6ff1
-- title:
--   Levi Log Chain: levi poincare chain
-- statement:
--   The Levi Log Chain construction uses the levi poincare chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormLogPotentialFormula.lean#L76-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormLogPotentialFormula.lean#L76-L90

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_d1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.LeviLogChain
variable {e : ℕ}

theorem GlobalTheory.LeviLogChain.levi_poincare_chain : ∀ {e m : ℕ} (k : (Fin e → ℂ) → ℝ) (r : Fin m → (Fin e → ℂ) → ℝ) (c : ℝ)
    (z w : Fin e → ℂ), ContDiffAt ℝ 2 k z → (∀ i, ContDiffAt ℝ 2 (r i) z) → (∀ i, 0 < r i z) →
    2 / Real.pi * levi (fun y => k y + -(c / 2) * ∑ i, Real.log (r i y)) z w =
      2 / Real.pi * levi k z w + c * ∑ i, (1 / Real.pi * ((fderiv ℝ (r i) z w ^ 2 +
        fderiv ℝ (r i) z (Complex.I • w) ^ 2) / 4) / r i z ^ 2 - 1 / Real.pi * levi (r i) z w / r i z) := by sorry
