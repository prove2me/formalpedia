-- Prove2me | Theorems.hex_dd.hex_74.Thm_GlobalTheory_CompanionTheory_RankinSelbergMellinContinuation_Gf_bound
-- name    : GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.Gf_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:19.944679+00:00
-- url     : https://prove2.me/theorems/dd74dda2-67cd-5bb5-b6f9-d87c7b3e2bdc
-- title:
--   Rankin Selberg Mellin Continuation: Gf bound
-- statement:
--   The Rankin Selberg Mellin Continuation construction uses the Gf bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L279-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L279-L307

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c1.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergMeromorphicContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.GodementSectionLocal
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel ENNReal ComplexConjugate
open Ad3
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.Gf_bound {ψ : AddChar F Circle} {μ₁ μ₂ : Fˣ →* ℂˣ} [MeasurableSpace F] [BorelSpace F]
    {V : Submodule ℂ (GL (Fin 2) F → ℂ)}
    (H : WhittakerModelGL2 ψ μ₁ μ₂ V) {W W' : GL (Fin 2) F → ℂ} (hW : W ∈ V) (hW' : W' ∈ V) {c : Fˣ →* ℂˣ}
    (hc : IsUnit1 c) {ε : ℝ} (hε : 0 < ε) {κ : GL (Fin 2) F} (hκ : κ ∈ integralGL F 2) :
    ∃ C B : ℝ, (∀ a, ‖Gf W W' c κ a‖ ≤ C * (modulus (a : F) : ℝ) ^ (-(2 * ε))) ∧
      ∀ a, Gf W W' c κ a ≠ 0 → (modulus (a : F) : ℝ) ≤ B := by sorry
