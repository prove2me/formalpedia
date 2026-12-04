-- Prove2me | Theorems.hex_e6.hex_d0.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_slice_bound
-- name    : Formalism.FourierDecayAlt.P.LeftFubiniLemmas.slice_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:49:59.263204+00:00
-- url     : https://prove2.me/theorems/e6d0d5d6-16b1-5a3c-bf07-8e3beca05833
-- title:
--   Left Fubini Lemmas: slice bound
-- statement:
--   The Left Fubini Lemmas construction uses the slice bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffBumpG.lean#L192-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffBumpG.lean#L192-L288

import Definitions.hex_9b.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaXiSplit
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_bf.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffBumpG
import Theorems.hex_8c.hex_13.Thm_Formalism_FourierDecayAlt_P_Ux10_slice_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.LeftFubiniLemmas.slice_bound (hp : 1 ≤ p) (σ : Equiv.Perm (Fin p)) (d : Fin p → ℂ) (hd : ∀ i, d i ≠ 0)
    (H : B.Mat k (p + 0 + ρ) → E)
    (hHc : ContinuousOn H {x | x ∈ B.GV k (p + 0 + ρ) ∧ U.DjU k (p + 0) ρ x ≠ 0}) (R : ℝ)
    (hR : ∀ x ∈ B.GV k (p + 0 + ρ), H x ≠ 0 → B.gN x ≤ R) :
    ∃ M C R' : ℝ, 0 ≤ M ∧
      Integrable (fun ξ : U.Xi k p 0 ρ σ => M * (Metric.closedBall (0 : U.Xi k p 0 ρ σ) C).indicator (fun _ => (1 : ℝ)) ξ)
        (U.muXi k p 0 ρ σ) ∧ ∀ (ξ : U.Xi k p 0 ρ σ) (Z : G.Mat 0) (γ : B.Mat k ρ), γ ∈ B.GV k ρ →
      ‖H (U.gaXi k ρ σ d ξ Z γ)‖ ≤
        M * (Metric.closedBall (0 : U.Xi k p 0 ρ σ) C).indicator (fun _ => (1 : ℝ)) ξ * bumpG R' γ := by sorry
