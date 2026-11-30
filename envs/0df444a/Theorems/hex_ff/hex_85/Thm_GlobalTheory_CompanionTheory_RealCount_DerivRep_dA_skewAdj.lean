-- Prove2me | Theorems.hex_ff.hex_85.Thm_GlobalTheory_CompanionTheory_RealCount_DerivRep_dA_skewAdj
-- name    : GlobalTheory.CompanionTheory.RealCount.DerivRep.dA_skewAdj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:22:30.795018+00:00
-- url     : https://prove2.me/theorems/ff85590d-e1e1-5911-a2e5-6a3376de694b
-- title:
--   Deriv Rep: d A skew Adj
-- statement:
--   The Deriv Rep construction uses the d A skew Adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCompactLieAction.lean#L303-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCompactLieAction.lean#L303-L314

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_69.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneParameterDifferentiable
import Definitions.hex_e8.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupGeneratedByExp
import Definitions.hex_eb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactLieAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.DerivRep
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {ρ : (Un n) →* (H →L[ℂ] H)}

theorem GlobalTheory.CompanionTheory.RealCount.DerivRep.dA_skewAdj (hρ : Continuous ρ) (hiso : ∀ k v, ‖ρ k v‖ = ‖v‖) {X : (Mn n)} (hX : Xᴴ = -X) (x y : H) :
    ⟪dA ρ X hX x, y⟫_ℂ = -⟪x, dA ρ X hX y⟫_ℂ := by sorry
