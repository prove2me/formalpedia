-- Prove2me | Theorems.hex_e7.hex_cf.Thm_GlobalTheory_CompanionTheory_Lbc_KillNlo_iterate_twist
-- name    : GlobalTheory.CompanionTheory.Lbc.KillNlo.iterate_twist
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:05:50.56548+00:00
-- url     : https://prove2.me/theorems/e7cf1786-c0e0-502d-bbc0-ba74678574b4
-- title:
--   Kill Nlo: iterate twist
-- statement:
--   The Kill Nlo construction uses the iterate twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInvOfPowEqOne.lean#L65-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInvOfPowEqOne.lean#L65-L81

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_59.hex_ba.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraExtra
import Definitions.hex_d5.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousInvOfPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel Filter Topology PositivityTheory.Lbc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Lbc GlobalTheory.CompanionTheory.Lbc.KillNlo
variable {G : Type} [Group G]

theorem GlobalTheory.CompanionTheory.Lbc.KillNlo.iterate_twist (θ : MulAut G) (u : G) (i : ℕ) (x : G) :
    (fun y => θ⁻¹ (u⁻¹ * y * u))^[i] x =
      (θ⁻¹ ^ i) ((tnorm θ i u)⁻¹ * x * tnorm θ i u) := by sorry
