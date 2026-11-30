-- Prove2me | Theorems.hex_ec.hex_7b.Thm_GlobalTheory_CompanionTheory_NormLB_Frame_div_self
-- name    : GlobalTheory.CompanionTheory.NormLB.Frame.div_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T20:28:29.43642+00:00
-- url     : https://prove2.me/theorems/ec7b8201-d98f-5c48-a48d-a269d6d70332
-- title:
--   Frame: div self
-- statement:
--   The Frame construction uses the div self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NormLineBundleDescent.lean#L110-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NormLineBundleDescent.lean#L110-L114

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_02.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormLineBundleDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormLB
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LBGerm
variable {X Y : Scheme.{0}} {L : LB X} {W W' : X.Opens}

theorem GlobalTheory.CompanionTheory.NormLB.Frame.div_self (hL : L.IsLB) (e : Frame L W) {T : X.Opens} (hT : T ≤ W) (hT' : T ≤ W) :
    e.div hL e T hT hT' = 1 := by sorry
