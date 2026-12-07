-- Prove2me | Theorems.hex_e9.hex_53.Thm_GlobalTheory_CompanionTheory_SplitSmooth_dg_fix
-- name    : GlobalTheory.CompanionTheory.SplitSmooth.dg_fix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:40:04.486903+00:00
-- url     : https://prove2.me/theorems/e953cbe9-6494-5161-b1be-af6161eef093
-- title:
--   Split Smooth: dg fix
-- statement:
--   The Split Smooth construction uses the dg fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitSmoothnessHypothesis.lean#L166-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitSmoothnessHypothesis.lean#L166-L183

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
import Definitions.hex_8b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenKerOfContinuous
import Definitions.hex_81.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitSmoothnessHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitSmooth
open GlobalTheory.CompanionTheory.SplitRep GlobalTheory.CompanionTheory.SplitPi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.SplitSmooth.dg_fix {χ : AddChar F Circle} {c₁ : Fˣ →* ℂˣ} (hc : Continuous c₁)
    {Ψ : F × F → ℂ} (hΨ : Ψ ∈ SBE (F × F)) :
    ∀ᶠ p : Fˣ × Fˣ in 𝓝 1, piS χ c₁ (dg2 p.1 p.2) Ψ = Ψ := by sorry
