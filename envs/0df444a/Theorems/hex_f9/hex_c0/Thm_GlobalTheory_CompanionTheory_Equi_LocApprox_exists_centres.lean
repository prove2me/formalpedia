-- Prove2me | Theorems.hex_f9.hex_c0.Thm_GlobalTheory_CompanionTheory_Equi_LocApprox_exists_centres
-- name    : GlobalTheory.CompanionTheory.Equi.LocApprox.exists_centres
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:52:54.39467+00:00
-- url     : https://prove2.me/theorems/f9c0e0a1-9f66-5dad-8413-31b0e999e664
-- title:
--   Loc Approx: exists centres
-- statement:
--   The Loc Approx construction uses the exists centres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocallyConstantBoxApproximation.lean#L86-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocallyConstantBoxApproximation.lean#L86-L113

import Mathlib
import Definitions.hex_0a.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetOff
import Definitions.hex_ca.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureLocalBallStatement
import Definitions.hex_89.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFactorSandwichApprox
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_74.hex_9a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherSide
import Definitions.hex_05.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantBoxApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter GlobalTheory.CompanionTheory.Equi
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Equi GlobalTheory.CompanionTheory.Equi.LocApprox
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.Equi.LocApprox.exists_centres (v : HeightOneSpectrum (𝓞 F)) (ι : Type) [Fintype ι] (k : ℕ)
    {K : Set (ι → Fv F v)} (hK : IsCompact K) :
    ∃ C : Finset (ι → Fv F v), (∀ c ∈ C, c ∈ K) ∧
      (∀ a ∈ C, ∀ b ∈ C, (∀ i, a i - b i ∈ ballV v k) → a = b) ∧
      ∀ y ∈ K, ∃ c ∈ C, ∀ i, y i - c i ∈ ballV v k := by sorry
