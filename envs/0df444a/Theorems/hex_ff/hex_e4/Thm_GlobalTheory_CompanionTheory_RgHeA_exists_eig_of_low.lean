-- Prove2me | Theorems.hex_ff.hex_e4.Thm_GlobalTheory_CompanionTheory_RgHeA_exists_eig_of_low
-- name    : GlobalTheory.CompanionTheory.RgHeA.exists_eig_of_low
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:36:02.062937+00:00
-- url     : https://prove2.me/theorems/ffe43396-e81f-5cd9-8677-8a5821ad9d75
-- title:
--   Rg He A: exists eig of low
-- statement:
--   The Rg He A construction uses the exists eig of low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEigOfLow.lean#L21-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEigOfLow.lean#L21-L70

import Mathlib
import Definitions.hex_7d.hex_83.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_EigA
import Definitions.hex_ee.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulInner
import Definitions.hex_eb.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientOrthogonalityRelationStatement
import Definitions.hex_5c.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalDegreeMatrixCoefficientNormStatement
import Definitions.hex_bc.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalDegreeSchurOrthogonalityStatement
import Definitions.hex_3f.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientIntertwinerAdjointStatement
import Definitions.hex_6b.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CyclicVectorIntertwinerDeterminedStatement
import Definitions.hex_b7.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEigOfLow
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods PositivityTheory.RgHe.A
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeA

theorem GlobalTheory.CompanionTheory.RgHeA.exists_eig_of_low {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    (T : A →L[ℂ] A) (hT : IsCompactOperator T) (hT' : IsSelfAdjoint T) (w₀ : A) (hw₀ : w₀ ≠ 0) (p : A) (d : ℝ) (hd : 0 < d)
    (h : ∀ a, ‖⟪p, a⟫_ℂ‖ ^ 2 / d ≤ (⟪a, T a⟫_ℂ).re) :
    ∃ (w : A) (c : ℝ), w ≠ 0 ∧ ‖p‖ ^ 2 / (2 * d) ≤ c ∧ T w = (c : ℂ) • w := by sorry
