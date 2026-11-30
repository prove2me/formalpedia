-- Prove2me | Theorems.hex_e3.hex_59.Thm_GlobalTheory_T_d01_comp_holomorphic_eq_d01_fderiv
-- name    : GlobalTheory.T.d01_comp_holomorphic_eq_d01_fderiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:25:24.351007+00:00
-- url     : https://prove2.me/theorems/e359e0d4-0a9d-4601-becd-28d46046b104
-- title:
--   T: d01 comp holomorphic eq d01 fderiv
-- statement:
--   The T construction uses the d01 comp holomorphic eq d01 fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D01CompHolomorphicMapStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D01CompHolomorphicMapStatement.lean#L9-L10

import Mathlib
import Definitions.hex_ff.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D01CompHolomorphicMap
import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_36.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D01CompHolomorphicMapStatement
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

theorem GlobalTheory.T.d01_comp_holomorphic_eq_d01_fderiv : ∀ {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] (φ : E' → E) (H : E → ℂ) (b v : E'), DifferentiableAt ℂ φ b → DifferentiableAt ℝ H (φ b) → d01 (fun c => H (φ c)) b v = d01 H (φ b) (fderiv ℂ φ b v) := by sorry
