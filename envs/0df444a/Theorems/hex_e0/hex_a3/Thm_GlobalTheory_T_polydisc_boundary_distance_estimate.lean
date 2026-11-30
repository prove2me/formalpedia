-- Prove2me | Theorems.hex_e0.hex_a3.Thm_GlobalTheory_T_polydisc_boundary_distance_estimate
-- name    : GlobalTheory.T.polydisc_boundary_distance_estimate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:33:41.0669+00:00
-- url     : https://prove2.me/theorems/e0a38440-968b-4750-9d42-92df031a09f0
-- title:
--   T: polydisc boundary distance estimate
-- statement:
--   The T construction uses the polydisc boundary distance estimate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscBoundaryDistanceEstimateStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscBoundaryDistanceEstimateStatement.lean#L10-L11

import Mathlib
import Definitions.hex_98.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscBoundaryDistanceEstimate
import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_ef.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalSectionSmoothPolydiscStatement
import Definitions.hex_f8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscBoundaryDistanceEstimateStatement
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

theorem GlobalTheory.T.polydisc_boundary_distance_estimate : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (σ : Fin m → Option (Fin e)), IsBoundary A L s D → IsAdaptedPolydisc A D ψ σ → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.ball (0 : Fin e → ℂ) ρ, ψ.symm z ∉ ⋃ i, D i → ∀ w : Fin e → ℂ, (∀ (i : Fin m) (k : Fin e), σ i = some k → ‖w k‖ ^ 2 ≤ ‖w k‖ ^ 2 / (‖z k‖ ^ 2 * tOf (z k) ^ 2)) ∧ ∀ i : Fin m, gradSqAt ψ (rComp L s i) z w / rComp L s i (ψ.symm z) ^ 2 ≤ Option.elim (σ i) 0 (fun k => ‖w k‖ ^ 2 / (‖z k‖ ^ 2 * tOf (z k) ^ 2)) + C * ∑ k, ‖w k‖ ^ 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → δ * Option.elim (σ i) 0 (fun k => ‖w k‖ ^ 2 / (‖z k‖ ^ 2 * tOf (z k) ^ 2)) / (36 * Real.pi ^ 3) - δ * C * ∑ k, ‖w k‖ ^ 2 ≤ gradSqAt ψ (rComp L s i) z w / rComp L s i (ψ.symm z) ^ 2 := by sorry
