-- Prove2me | Theorems.hex_de.hex_43.Thm_GlobalTheory_OddFrame_reduces_of_det_evM_eq_zero
-- name    : GlobalTheory.OddFrame.reduces_of_det_evM_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:17:33.882664+00:00
-- url     : https://prove2.me/theorems/de43cc7d-71df-5cff-83f2-cc56de5ebdff
-- title:
--   Odd Frame: reduces of det ev M eq zero
-- statement:
--   The Odd Frame construction uses the reduces of det ev M eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReducesOfDetEvMEqZero.lean#L179-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReducesOfDetEvMEqZero.lean#L179-L311

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_b6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelOneSimpleZeroFormAtPoint
import Definitions.hex_52.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EtaSixProductDifferentiable
import Definitions.hex_0f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducesOfDetEvMEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame
open UpperHalfPlane Filter
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology

theorem GlobalTheory.OddFrame.reduces_of_det_evM_eq_zero : ∀ (Γ : Subgroup SL(2, ℤ)) (r : ℕ) (s : Fin r → SL(2, ℤ)) (w : Fin r → ℤ)
    (F : Fin r → ℍ → ℂ) (τ₀ : ℍ), _root_.GlobalTheory.OddFrame.IsReps Γ s → (∀ j, Odd (w j) ∧ _root_.GlobalTheory.OddFrame.IsMF Γ (w j) (F j)) →
    (_root_.GlobalTheory.OddFrame.evM s w F τ₀).det = 0 → _root_.GlobalTheory.OddFrame.Reduces Γ w F := by sorry
