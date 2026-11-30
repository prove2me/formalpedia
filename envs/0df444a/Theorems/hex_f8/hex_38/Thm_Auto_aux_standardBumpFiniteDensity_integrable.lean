-- Prove2me | Theorems.hex_f8.hex_38.Thm_Auto_aux_standardBumpFiniteDensity_integrable
-- name    : Auto.aux_standardBumpFiniteDensity_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:10:06.902505+00:00
-- url     : https://prove2.me/theorems/f838d004-9a26-4331-bf21-efbfaf101505
-- title:
--   Auto: aux standard Bump Finite Density integrable
-- statement:
--   For `Auto.standardBumpProperties`, every finite physical-side
--    density is integrable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1247-L1254
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1247-L1254

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_standardBumpFiniteDensity_integrable (n : ℕ) :
    Integrable (aux_standardBumpFiniteDensity n) := by sorry
