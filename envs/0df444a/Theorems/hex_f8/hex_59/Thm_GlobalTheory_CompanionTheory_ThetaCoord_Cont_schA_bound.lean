-- Prove2me | Theorems.hex_f8.hex_59.Thm_GlobalTheory_CompanionTheory_ThetaCoord_Cont_schA_bound
-- name    : GlobalTheory.CompanionTheory.ThetaCoord.Cont.schA_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:16:55.19308+00:00
-- url     : https://prove2.me/theorems/f85981db-dae6-59bd-a337-f262468f18ec
-- title:
--   Cont: sch A bound
-- statement:
--   The Cont construction uses the sch A bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IndicatorMemSBOfIsClopen.lean#L163-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IndicatorMemSBOfIsClopen.lean#L163-L183

import Mathlib
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitDom
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_67.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndicatorMemSBOfIsClopen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.WeilM Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory GlobalTheory.CompanionTheory.ThetaCoord
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaCoord GlobalTheory.CompanionTheory.ThetaCoord.Cont
variable {F : Type} [Field F] [NumberField F] {κ : Type}
open scoped Classical

theorem GlobalTheory.CompanionTheory.ThetaCoord.Cont.schA_bound [Fintype κ] {Φ : (κ → AF F) → ℂ} (hΦ : Φ ∈ schA F κ) :
    Continuous Φ ∧ ∀ K : Set (κ → AF F), IsCompact K →
      ∃ u : (κ → F) → ℝ, Summable u ∧ ∀ ξ, ∀ a ∈ K, ‖Φ (ratA ξ + a)‖ ≤ u ξ := by sorry
