-- Prove2me | Theorems.hex_ee.hex_d5.Thm_P2M_GlobalTheory_FLam_____609491750281
-- name    : P2M_GlobalTheory_FLam_____609491750281
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:43:14.878601+00:00
-- url     : https://prove2.me/theorems/eed5e6a8-eb60-5ca2-9815-9f0068306fbf
-- title:
--   P2 M Global Theory FLam     609491750281: P2 M Global Theory FLam     609491750281
-- statement:
--   The P2 M Global Theory FLam     609491750281 construction uses the P2 M Global Theory FLam     609491750281 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAinfFrameLiftTwistedFrobenius.lean#L33-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAinfFrameLiftTwistedFrobenius.lean#L33-L52

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxStep
import Definitions.hex_ee.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAinfFrameLiftTwistedFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.FLam

theorem P2M_GlobalTheory_FLam_____609491750281 {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] {ε : PreTilt O p} (F : BFrame ε) :
    F.σ F.τ = p * F.τ := by sorry

alias «GlobalTheory».«FLam».«σ_τ» := P2M_GlobalTheory_FLam_____609491750281
