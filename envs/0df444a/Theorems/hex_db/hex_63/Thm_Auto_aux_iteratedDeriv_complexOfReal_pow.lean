-- Prove2me | Theorems.hex_db.hex_63.Thm_Auto_aux_iteratedDeriv_complexOfReal_pow
-- name    : Auto.aux_iteratedDeriv_complexOfReal_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:46:30.436276+00:00
-- url     : https://prove2.me/theorems/db6345f5-d499-45af-9398-a481e2f0d4e9
-- title:
--   Auto: aux iterated Deriv complex Of Real pow
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this evaluates all iterated derivatives of
--   the real restriction of a complex monomial, including the vanishing orders above its degree.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3132-L3160
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3132-L3160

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

theorem Auto.aux_iteratedDeriv_complexOfReal_pow (m q : ℕ) (x : ℝ) :
    iteratedDeriv q (fun t : ℝ => (t : ℂ) ^ m) x =
      (m.descFactorial q : ℂ) * (x : ℂ) ^ (m - q) := by sorry
