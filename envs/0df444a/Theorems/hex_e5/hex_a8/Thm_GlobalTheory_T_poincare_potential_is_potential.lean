-- Prove2me | Theorems.hex_e5.hex_a8.Thm_GlobalTheory_T_poincare_potential_is_potential
-- name    : GlobalTheory.T.poincare_potential_is_potential
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:33:48.464677+00:00
-- url     : https://prove2.me/theorems/e5a822d6-a0f9-4dc5-b83e-4240df8b3dd1
-- title:
--   T: poincare potential is potential
-- statement:
--   The T construction uses the poincare potential is potential property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincarePotentialIsPotentialStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincarePotentialIsPotentialStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ff.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincarePotentialIsPotential
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_2a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincarePotentialIsPotentialStatement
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

theorem GlobalTheory.T.poincare_potential_is_potential : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (K : LocPot X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X) (c : ℝ), IsPotential A K → IsBoundary A L s D → IsPotentialOn A (⋃ i, D i)ᶜ (poincarePot K L s c) := by sorry
