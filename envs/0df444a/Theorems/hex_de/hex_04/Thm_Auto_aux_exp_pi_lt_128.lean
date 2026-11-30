-- Prove2me | Theorems.hex_de.hex_04.Thm_Auto_aux_exp_pi_lt_128
-- name    : Auto.aux_exp_pi_lt_128
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:28.997103+00:00
-- url     : https://prove2.me/theorems/de042acf-2cec-5fc2-97d6-99a867a64256
-- title:
--   Auto: aux exp pi lt 128
-- statement:
--   The Auto construction uses the aux exp pi lt 128 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10884-L10893
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10884-L10893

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

theorem Auto.aux_exp_pi_lt_128 : Real.exp Real.pi < (2 : ℝ) ^ 7 := by sorry
