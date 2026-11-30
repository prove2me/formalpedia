-- Prove2me | Theorems.hex_f7.hex_5e.Thm_GlobalTheory_T_ddc_boundary_potential_eq_form
-- name    : GlobalTheory.T.ddc_boundary_potential_eq_form
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:17:46.378135+00:00
-- url     : https://prove2.me/theorems/f75ef2d2-4714-4e22-b809-c4049307402a
-- title:
--   T: ddc boundary potential eq form
-- statement:
--   The T construction uses the ddc boundary potential eq form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcBoundaryPotentialEqFormStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcBoundaryPotentialEqFormStatement.lean#L7-L8

import Mathlib
import Definitions.hex_56.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcBoundaryPotentialEqForm
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_b6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcBoundaryPotentialEqFormStatement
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

theorem GlobalTheory.T.ddc_boundary_potential_eq_form : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X), IsBoundary A L s D → ∀ (i : Fin m) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)), IsCompatChart A ψ → ∀ z ∈ ψ.target, ψ.symm z ∉ D i → ∀ w, ddcAt ψ (rComp L s i) z w = formAt ψ (L i) z w := by sorry
