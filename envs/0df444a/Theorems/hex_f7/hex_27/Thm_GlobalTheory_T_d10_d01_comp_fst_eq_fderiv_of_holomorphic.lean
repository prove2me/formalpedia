-- Prove2me | Theorems.hex_f7.hex_27.Thm_GlobalTheory_T_d10_d01_comp_fst_eq_fderiv_of_holomorphic
-- name    : GlobalTheory.T.d10_d01_comp_fst_eq_fderiv_of_holomorphic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:25:40.331544+00:00
-- url     : https://prove2.me/theorems/f7273811-d82e-5370-9841-0e1972812b05
-- title:
--   T: d10 d01 comp fst eq fderiv of holomorphic
-- statement:
--   The T construction uses the d10 d01 comp fst eq fderiv of holomorphic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D10D01PullbackHolomorphicStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D10D01PullbackHolomorphicStatement.lean#L9-L10

import Mathlib
import Definitions.hex_9d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10D01PullbackHolomorphic
import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_e6.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10D01PullbackHolomorphicStatement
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

theorem GlobalTheory.T.d10_d01_comp_fst_eq_fderiv_of_holomorphic : ∀ {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {g m : ℕ} (φ : E' → E) (F : Pt E g → Ext m) (G : Pt E g → ℂ) (P w : Pt E' g), DifferentiableAt ℂ φ P.1 → DifferentiableAt ℝ F (φ P.1, P.2) → DifferentiableAt ℝ G (φ P.1, P.2) → d10 (fun Q : Pt E' g => F (φ Q.1, Q.2)) P w = d10 F (φ P.1, P.2) (fderiv ℂ φ P.1 w.1, w.2) ∧ d01 (fun Q : Pt E' g => F (φ Q.1, Q.2)) P w = d01 F (φ P.1, P.2) (fderiv ℂ φ P.1 w.1, w.2) ∧ d10 (fun Q : Pt E' g => G (φ Q.1, Q.2)) P w = d10 G (φ P.1, P.2) (fderiv ℂ φ P.1 w.1, w.2) := by sorry
