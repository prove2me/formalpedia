-- Prove2me | Theorems.hex_fc.hex_a5.Thm_GlobalTheory_CompanionTheory_GodementH_godement_sum
-- name    : GlobalTheory.CompanionTheory.GodementH.godement_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:22:40.810216+00:00
-- url     : https://prove2.me/theorems/fca572a0-5d65-5e79-a206-fbacbb11e702
-- title:
--   Godement H: godement sum
-- statement:
--   The Godement H construction uses the godement sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinSeriesConvergent.lean#L430-L509
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinSeriesConvergent.lean#L430-L509

import Mathlib
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Definitions.hex_e6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbBar
import Definitions.hex_56.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegersBoundedEmbeddingsCountStatement
import Definitions.hex_e9.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenominatorBoundByHeightStatement
import Definitions.hex_01.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticIntegralCoefficientsBoundStatement
import Definitions.hex_c6.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableHeightPowOfPolynomialCountStatement
import Definitions.hex_9e.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftInvertibleExistsNonzeroMinorStatement
import Definitions.hex_51.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PluckerMinorsDetermineColumnSpaceStatement
import Definitions.hex_de.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceMinorHeightBoundStatement
import Definitions.hex_40.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMinorHeightBoundStatement
import Definitions.hex_ac.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardCompactEntriesIntegralStatement
import Definitions.hex_e7.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormFinitePlaceBoundStatement
import Definitions.hex_9f.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormInfinitePlaceBoundStatement
import Definitions.hex_3f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSeriesConvergent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
open GlobalTheory.CompanionTheory.GodementH
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementH

theorem GlobalTheory.CompanionTheory.GodementH.godement_sum : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n : ℕ) (Y : Spc F E n) (r s : ℕ), B.IsGood σ → 1 ≤ n → (Y.IsHerm σ B r s ∨ Y.IsSkew σ B r s) → ∀ (b : GL (Fin n ⊕ Fin n) E) (K : Subgroup (G2 σ Y)) (a : G2 σ Y → ℝ), IsFrame2 σ Y b → IsStdK (σ := σ) (Y := Y) B b K → IsHgt K a → ∃ σ₀ : ℝ, ∀ σ' : ℝ, σ₀ < σ' → ∃ (C : ℝ) (N : ℕ), ∀ x : G2 σ Y, Summable (fun q : Cos σ Y => a ((Quotient.out q).1 * x) ^ σ') ∧ ∑' q : Cos σ Y, a ((Quotient.out q).1 * x) ^ σ' ≤ C * (ht2 x : ℝ) ^ N := by sorry
