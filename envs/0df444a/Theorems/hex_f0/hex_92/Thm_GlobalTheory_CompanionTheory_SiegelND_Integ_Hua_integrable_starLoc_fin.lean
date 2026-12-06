-- Prove2me | Theorems.hex_f0.hex_92.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_integrable_starLoc_fin
-- name    : GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.integrable_starLoc_fin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:06:24.251143+00:00
-- url     : https://prove2.me/theorems/f0920666-194c-5dcd-96f1-01e69a42e047
-- title:
--   Hua: integrable star Loc fin
-- statement:
--   The Hua construction uses the integrable star Loc fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteAdelicSiegelWeilIntegralIdentity.lean#L25-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteAdelicSiegelWeilIntegralIdentity.lean#L25-L57

import Mathlib
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_d6.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermInf
import Definitions.hex_7a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermOf
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_00.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableOverLatticeQuotientLocallyConstantStatement
import Definitions.hex_11.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummablePeriodicBoundByDenominatorStatement
import Definitions.hex_76.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableDenominatorPowerOfLtStatement
import Definitions.hex_1c.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteAdelicIntegralInvariantOpenSubgroupStatement
import Definitions.hex_7c.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianFiniteAdelesDenseRationalStatement
import Definitions.hex_a4.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScaledIntegralHermitianInOpenSubgroupStatement
import Definitions.hex_b9.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLocalOrbitalIntegralBoundedStatement
import Definitions.hex_1f.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteAdelicSiegelWeilIntegralIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Hua
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Hua

theorem GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.integrable_starLoc_fin : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
  IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J →
  ∀ n : ℕ, 2 * n < M → ∀ ψ : AddChar (AF F) ℂ, IsCharAF F ψ →
  ∀ μ : Measure (Fin n → Fin M → Af F ⊗[F] E), μ.IsAddHaarMeasure →
  ∀ ν : Measure (HermR (Af F) σ n), ν.IsAddHaarMeasure →
  ∀ Q : (Fin n → Fin M → Af F ⊗[F] E) → ℂ, IsSB Q →
    Integrable (starLoc (Af F) σ J (psiFin F ψ) μ Q) ν := by sorry
