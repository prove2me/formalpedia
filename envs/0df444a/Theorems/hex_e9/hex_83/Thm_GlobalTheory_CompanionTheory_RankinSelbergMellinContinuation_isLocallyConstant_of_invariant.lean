-- Prove2me | Theorems.hex_e9.hex_83.Thm_GlobalTheory_CompanionTheory_RankinSelbergMellinContinuation_isLocallyConstant_of_invariant
-- name    : GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.isLocallyConstant_of_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:28.8016+00:00
-- url     : https://prove2.me/theorems/e983479b-95d3-5ff6-b13f-b8962c4af90f
-- title:
--   Rankin Selberg Mellin Continuation: is Locally Constant of invariant
-- statement:
--   The Rankin Selberg Mellin Continuation construction uses the is Locally Constant of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L14-L22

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

theorem GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.isLocallyConstant_of_invariant {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (f : G → X) (U : Subgroup G) (hU : IsOpen (U : Set G))
    (h : ∀ g, ∀ u ∈ U, f (g * u) = f g) : IsLocallyConstant f := by sorry
