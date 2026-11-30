-- Prove2me | Theorems.hex_ef.hex_a4.Thm_GlobalTheory_CompanionTheory_Lbc_KillNlo_tnorm_mul_of_comm
-- name    : GlobalTheory.CompanionTheory.Lbc.KillNlo.tnorm_mul_of_comm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:23:58.216707+00:00
-- url     : https://prove2.me/theorems/efa48cae-8072-578a-a2fa-7023f9e77052
-- title:
--   Kill Nlo: tnorm mul of comm
-- statement:
--   The Kill Nlo construction uses the tnorm mul of comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInvOfPowEqOne.lean#L52-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInvOfPowEqOne.lean#L52-L63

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

theorem GlobalTheory.CompanionTheory.Lbc.KillNlo.tnorm_mul_of_comm {T : Subgroup G} {θ : MulAut G} (h : T.map θ.toMonoidHom = T)
    (hc : ∀ x ∈ T, ∀ y ∈ T, x * y = y * x) (i : ℕ) {x y : G} (hx : x ∈ T) (hy : y ∈ T) :
    tnorm θ i (x * y) = tnorm θ i x * tnorm θ i y := by sorry
