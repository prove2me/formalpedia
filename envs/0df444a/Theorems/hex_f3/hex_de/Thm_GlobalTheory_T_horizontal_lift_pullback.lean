-- Prove2me | Theorems.hex_f3.hex_de.Thm_GlobalTheory_T_horizontal_lift_pullback
-- name    : GlobalTheory.T.horizontal_lift_pullback
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:27:22.066133+00:00
-- url     : https://prove2.me/theorems/f3deaa79-be31-5e76-9edf-02afeedd85eb
-- title:
--   T: horizontal lift pullback
-- statement:
--   The T construction uses the horizontal lift pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HorizontalLiftPullbackStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HorizontalLiftPullbackStatement.lean#L9-L10

import Mathlib
import Definitions.hex_78.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalLiftPullback
import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_ee.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalLiftPullbackStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.horizontal_lift_pullback : ∀ {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {g : ℕ} (τ : E → Matrix (Fin g) (Fin g) ℂ) (φ : E' → E) (P : Pt E' g) (v : E'), DifferentiableAt ℂ φ P.1 → (∀ i j, DifferentiableAt ℂ (fun b => τ b i j) (φ P.1)) → hor (τ ∘ φ) P v = (v, (hor τ (φ P.1, P.2) (fderiv ℂ φ P.1 v)).2) := by sorry
