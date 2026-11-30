-- Prove2me | Theorems.hex_eb.hex_9f.Thm_GlobalTheory_CompanionTheory_Lbc_KillNlo_continuous_inv_of_pow_eq_one
-- name    : GlobalTheory.CompanionTheory.Lbc.KillNlo.continuous_inv_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:05:43.600511+00:00
-- url     : https://prove2.me/theorems/eb9f1b9e-a63f-58b6-966e-d1cc0b6dbc9f
-- title:
--   Kill Nlo: continuous inv of pow eq one
-- statement:
--   The Kill Nlo construction uses the continuous inv of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInvOfPowEqOne.lean#L97-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInvOfPowEqOne.lean#L97-L111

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

theorem GlobalTheory.CompanionTheory.Lbc.KillNlo.continuous_inv_of_pow_eq_one [TopologicalSpace G] {θ : MulAut G} (hc : Continuous θ)
    {l : ℕ} (hl : 0 < l) (hθ : θ ^ l = 1) : Continuous (θ⁻¹ : MulAut G) := by sorry
