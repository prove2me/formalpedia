-- Prove2me | Theorems.hex_f6.hex_38.Thm_GlobalTheory_CompanionTheory_PresSobA_mol_family
-- name    : GlobalTheory.CompanionTheory.PresSobA.mol_family
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:09:39.908223+00:00
-- url     : https://prove2.me/theorems/f6385585-cfa4-5429-b23a-a7f28a147448
-- title:
--   Pres Sob A: mol family
-- statement:
--   The Pres Sob A construction uses the mol family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SobolevSpacePreserved.lean#L57-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SobolevSpacePreserved.lean#L57-L88

import Mathlib
import Definitions.hex_b6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartAndRightWordsSmooth
import Definitions.hex_a7.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixExpCurveDerivativeStatement
import Definitions.hex_47.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularRepresentationContinuousStatement
import Definitions.hex_c5.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LpIntegralAePointwiseStatement
import Definitions.hex_a6.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ApproximateIdentityExistsStatement
import Definitions.hex_55.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationDifferentiableStatement
import Definitions.hex_f4.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationRightTranslateStatement
import Definitions.hex_ff.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationEvaluationContinuousStatement
import Definitions.hex_67.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeRightBasisExpansionStatement
import Definitions.hex_58.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L2LimitEqPointwiseLimitHoldsStatement
import Definitions.hex_84.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftConvolutionApproximationStatement
import Definitions.hex_9d.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationAeEqConvolutionStatement
import Definitions.hex_5b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedDerivativeSystemSmoothStatement
import Definitions.hex_c9.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightTranslateDerivativeIntegralStatement
import Definitions.hex_a7.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevSequenceUniformCauchyStatement
import Definitions.hex_31.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformLimitRightDerivativesStatement
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_c2.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevSpacePreserved
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.PresSobA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresSobA
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem GlobalTheory.CompanionTheory.PresSobA.mol_family (hU : Unimod) (x : List (Bool × Fin n × Fin n) → Lp V 2 μ)
    (hx : ∀ w p, HasDerivAt (fun t : ℝ => rR μ V (expC (bs p) t) (x w)) (x (p :: w)) 0)
    {φ : Mat n → ℝ} (hφ : IsTest φ) :
    (∀ w, ContDiffOn ℝ ∞ (Mol μ φ (⇑(x w))) (GLs n)) ∧
      ∀ w p, ∀ z ∈ GLs n, Rd (bs p) (Mol μ φ (⇑(x w))) z = Mol μ φ (⇑(x (p :: w))) z := by sorry
