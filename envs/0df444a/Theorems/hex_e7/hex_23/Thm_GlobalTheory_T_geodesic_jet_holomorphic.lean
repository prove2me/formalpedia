-- Prove2me | Theorems.hex_e7.hex_23.Thm_GlobalTheory_T_geodesic_jet_holomorphic
-- name    : GlobalTheory.T.geodesic_jet_holomorphic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:39:30.382626+00:00
-- url     : https://prove2.me/theorems/e723966a-3813-545e-aa23-c3ff32c8948b
-- title:
--   T: geodesic jet holomorphic
-- statement:
--   The T construction uses the geodesic jet holomorphic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeodesicJetHolomorphicStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeodesicJetHolomorphicStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeodesicJetHolomorphic
import Mathlib
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_90.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeodesicJetHolomorphicStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.geodesic_jet_holomorphic : ∀ (d : ℕ) (U : Set (ReciprocityTheory.L2DbarEstimates.V d)) (b : ReciprocityTheory.L2DbarEstimates.V d → Matrix (Fin d) (Fin d) ℂ) (g : ReciprocityTheory.L2DbarEstimates.V d → ReciprocityTheory.L2DbarEstimates.V d), IsOpen U → (∀ n, ContDiffOn ℝ ∞ (GlobalTheory.ChernReg.jet b n) (U ×ˢ (Set.univ : Set (ReciprocityTheory.L2DbarEstimates.V d)))) → DifferentiableOn ℂ g U → ∀ z ∈ U, ∀ (ξ : ReciprocityTheory.L2DbarEstimates.V d) (u : ℝ → ReciprocityTheory.L2DbarEstimates.V d), ContDiffAt ℝ ∞ u 0 → (∀ n, iteratedDeriv n u 0 = GlobalTheory.ChernReg.jet b n (z, ξ)) → ∀ (n : ℕ), iteratedDeriv n (g ∘ u) 0 = (GlobalTheory.ChernReg.holSpray b)^[n] (g ∘ Prod.fst) (z, ξ) := by sorry
