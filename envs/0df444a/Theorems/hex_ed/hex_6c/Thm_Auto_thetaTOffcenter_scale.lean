-- Prove2me | Theorems.hex_ed.hex_6c.Thm_Auto_thetaTOffcenter_scale
-- name    : Auto.thetaTOffcenter_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:42.332359+00:00
-- url     : https://prove2.me/theorems/ed6cfe38-92b2-4ebe-9abd-580d44b83672
-- title:
--   Auto: theta TOffcenter scale
-- statement:
--   The Auto construction uses the theta TOffcenter scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L360-L377
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L360-L377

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

theorem Auto.thetaTOffcenter_scale (R c v : ℝ) (hR : 0 < R) (hc : 0 < c)
    (h : 1 + |v| ≤ c * R) :
    Real.rpow R (-(3 / 2 : ℝ)) ≤
      Real.rpow c (3 / 2 : ℝ) * Real.rpow (bracketBump v) (3 / 2 : ℝ) := by sorry
