-- Prove2me | Theorems.hex_e6.hex_42.Thm_Ad3_S_PLB_D_bound
-- name    : Ad3.S.PLB.D_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:43.07848+00:00
-- url     : https://prove2.me/theorems/e6421e18-d25d-52a7-87ec-511a4b94ce18
-- title:
--   PLB: D bound
-- statement:
--   The PLB construction uses the D bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/StripEstimates/SecondDifferenceCpowBound.lean#L153-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/StripEstimates/SecondDifferenceCpowBound.lean#L153-L158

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

theorem Ad3.S.PLB.D_bound (k : ℕ) (s : ℂ) (hs : -2 ≤ s.re) :
    ‖D k s‖ ≤ ‖s‖ * ‖s + 1‖ * (2 * ((k : ℝ) + 1) ^ (-s.re - 2)) := by sorry
