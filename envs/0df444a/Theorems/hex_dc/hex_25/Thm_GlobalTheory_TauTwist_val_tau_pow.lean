-- Prove2me | Theorems.hex_dc.hex_25.Thm_GlobalTheory_TauTwist_val_tau_pow
-- name    : GlobalTheory.TauTwist.val_tau_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:44:54.474656+00:00
-- url     : https://prove2.me/theorems/dc25a273-4d3b-56d7-8f91-f5507922dd59
-- title:
--   Tau Twist: val tau pow
-- statement:
--   The Tau Twist construction uses the val tau pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteNormalising.lean#L102-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteNormalising.lean#L102-L108

import Mathlib
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TauTwist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusExt
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
variable {n : ℕ} (hc : ∀ y, D.c y ^ n = 1)
include hc

theorem GlobalTheory.TauTwist.val_tau_pow (hB : D.TauBimult) (a b : D.X) {T : Over (Sp R)} (κ : T ⟶ TK R) {z : T.left} {J}
    (hJ : Good D.P.L z J) :
    val (D.tau a b) κ.left z J ^ n ^ 2 = val (D.tau (n • a) (n • b)) κ.left z J * val (canK hc a b) κ.left z J := by sorry
