-- Prove2me | Theorems.hex_e7.hex_22.Thm_GlobalTheory_CompanionTheory_RankinSelbergMellinContinuation_integrand_eq
-- name    : GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.integrand_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:03.228757+00:00
-- url     : https://prove2.me/theorems/e7229fcf-b405-57e0-af05-cd8777abb556
-- title:
--   Rankin Selberg Mellin Continuation: integrand eq
-- statement:
--   The Rankin Selberg Mellin Continuation construction uses the integrand eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L265-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L265-L270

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

theorem GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.integrand_eq (W W' : GL (Fin 2) F → ℂ) (c : Fˣ →* ℂˣ) (κ : GL (Fin 2) F) (s : ℂ) (a : Fˣ) :
    W (dg2 a 1 * κ) * conj (W' (dg2 a 1 * κ)) * ((c a : ℂˣ) : ℂ) * mp a (s - 1) =
      Gf W W' c κ a * mp a s := by sorry
