-- Prove2me | Theorems.hex_fa.hex_b3.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_movePt_9dc736f8e6bb
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_movePt_9dc736f8e6bb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:32:22.986527+00:00
-- url     : https://prove2.me/theorems/fab3656f-22ff-51b6-9541-9fbb7975169c
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift pt Eval  Ext move Pt 9dc736f8e6bb: P2 M Ground Theory PAdic Hodge Teich Lift pt Eval  Ext move Pt 9dc736f8e6bb
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift pt Eval  Ext move Pt 9dc736f8e6bb construction uses the P2 M Ground Theory PAdic Hodge Teich Lift pt Eval  Ext move Pt 9dc736f8e6bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L473-L482
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L473-L482

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)

theorem P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_movePt_9dc736f8e6bb {s : L} (hs : ‖s‖ < T.ptRad ξ) {ρ0 : Set.Ioo (0 : ℝ) 1}
    (hr : T.ptRad (T.movePt hξ hs) ≤ ρ0) :
    T.ptEval (T.isPrimOne_movePt hξ hs) hr (T.ξExt ξ ρ0) = T.ptSharp (T.isPrimOne_movePt hξ hs) s := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«ptEval_ξExt_movePt» := P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_movePt_9dc736f8e6bb
