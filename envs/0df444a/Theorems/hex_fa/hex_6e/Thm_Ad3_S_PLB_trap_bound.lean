-- Prove2me | Theorems.hex_fa.hex_6e.Thm_Ad3_S_PLB_trap_bound
-- name    : Ad3.S.PLB.trap_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:18.337073+00:00
-- url     : https://prove2.me/theorems/fa6e4882-0183-5861-ac08-d2f2b3f6b048
-- title:
--   PLB: trap bound
-- statement:
--   The PLB construction uses the trap bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/StripEstimates/SecondDifferenceCpowBound.lean#L94-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/StripEstimates/SecondDifferenceCpowBound.lean#L94-L142

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_be.hex_0c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_SecondDifferenceCpowBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology NumberField IsDedekindDomain
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real ArithmeticFunction.Moebius NumberTheorySymbols
open Ad3 Ad3.S
open Ad3.S.PLB

theorem Ad3.S.PLB.trap_bound (x : ℝ) (hx : 0 < x) (s : ℂ) (hs : -2 ≤ s.re) :
    ‖(s - 1) / 2 * ((x : ℂ) ^ (-s) + ((x : ℂ) + 1) ^ (-s)) - ((x : ℂ) ^ (1 - s) - ((x : ℂ) + 1) ^ (1 - s))‖ ≤
      1 / 2 * (‖s - 1‖ * (‖s‖ * (‖s + 1‖ * x ^ (-s.re - 2)))) := by sorry
