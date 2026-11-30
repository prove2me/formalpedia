-- Prove2me | Theorems.hex_df.hex_00.Thm_GlobalTheory_T_poincare_form_bound_of_ddc
-- name    : GlobalTheory.T.poincare_form_bound_of_ddc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:44:39.605206+00:00
-- url     : https://prove2.me/theorems/df008b0d-0d33-4202-9a0d-9b689bcecc62
-- title:
--   T: poincare form bound of ddc
-- statement:
--   The T construction uses the poincare form bound of ddc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareFormBoundOfDdcStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareFormBoundOfDdcStatement.lean#L7-L8

import Mathlib
import Definitions.hex_21.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormBoundOfDdc
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormBoundOfDdcStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.poincare_form_bound_of_ddc : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (K : LocPot X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X) (Kc c : ℝ), IsPotential A K → IsBoundary A L s D → 0 < Kc → (∀ (i : Fin m) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)), IsCompatChart A ψ → ∀ z ∈ ψ.target, ψ.symm z ∉ ⋃ j, D j → ∀ w, |ddcAt ψ (rComp L s i) z w| ≤ Kc * formAt ψ K z w) → (∀ ψ : OpenPartialHomeomorph X (Fin e → ℂ), IsCompatChart A ψ → ∀ z ∈ ψ.target, ∀ w, 0 ≤ formAt ψ K z w) → 0 < c → 2 * c * m * Kc ≤ Real.exp 1 → TwoSided A K L s D c := by sorry
