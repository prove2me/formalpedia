-- Prove2me | Theorems.hex_f1.hex_1e.Thm_Auto_thetaTOffcenter_integrable_shift
-- name    : Auto.thetaTOffcenter_integrable_shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:03.855472+00:00
-- url     : https://prove2.me/theorems/f11e313a-cf3a-5f99-aef0-0f3c520a022a
-- title:
--   Auto: theta TOffcenter integrable shift
-- statement:
--   The Auto construction uses the theta TOffcenter integrable shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L339-L358
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L339-L358

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section

theorem Auto.thetaTOffcenter_integrable_shift (R v : ℝ) (hR : 0 < R) :
    Integrable (fun t : ℝ ↦ bracketBump (v - t * R) ^ 2) := by sorry
