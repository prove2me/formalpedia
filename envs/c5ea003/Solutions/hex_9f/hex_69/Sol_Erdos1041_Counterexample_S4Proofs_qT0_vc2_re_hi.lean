-- Prove2me | solution 1 for Erdos1041.Counterexample.S4Proofs.qT0_vc2_re_hi
-- status  : ACCEPTED   (prove)
-- author  : @willcook
-- created : 2026-09-27T20:19:44.671909+00:00
-- url     : https://prove2.me/submissions/4071babc-7c76-4bf7-84bb-6326246e96a9

import Definitions.hex_cb.hex_7a.Def_ErdosProblems_Erdos1041_Counterexample_Defs
import Definitions.hex_62.hex_c1.Def_ErdosProblems_Erdos1041_Counterexample_InstanceCritical
import Theorems.hex_3a.hex_e8.Thm_Erdos1041_Counterexample_S4Proofs_qq0_Q
import Theorems.hex_93.hex_93.Thm_Erdos1041_Counterexample_S4Proofs_qq1_Q
import Theorems.hex_b3.hex_c5.Thm_Erdos1041_Counterexample_S4Proofs_qq2_Q
import Theorems.hex_f2.hex_b8.Thm_Erdos1041_Counterexample_S4Proofs_qq3_Q
import Theorems.hex_be.hex_4a.Thm_Erdos1041_Counterexample_S4Proofs_qq4_Q
import Theorems.hex_c4.hex_a5.Thm_Erdos1041_Counterexample_S4Proofs_qq5_Q
import Theorems.hex_bd.hex_99.Thm_Erdos1041_Counterexample_S4Proofs_qq6_Q
import Theorems.hex_11.hex_52.Thm_Erdos1041_Counterexample_S4Proofs_qq7_Q
import Theorems.hex_2a.hex_66.Thm_Erdos1041_Counterexample_S4Proofs_vc2_p7
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open scoped ComplexConjugate NNReal

open Erdos1041
open Erdos1041.Counterexample
open Erdos1041.Counterexample.S4Proofs
open Erdos1041 in
open Erdos1041.Counterexample in
open Erdos1041.Counterexample.S4Proofs in
theorem solution : (qT0 vc2).re ≤ (355686791 / 100000000000000 : ℝ) := by
  unfold qT0
  rw [vc2_p7, vc2_p6, vc2_p5, vc2_p4, vc2_p3, vc2_p2]
  unfold vc2
  simp only [qq0_Q, qq1_Q, qq2_Q, qq3_Q, qq4_Q, qq5_Q, qq6_Q, qq7_Q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  norm_num
