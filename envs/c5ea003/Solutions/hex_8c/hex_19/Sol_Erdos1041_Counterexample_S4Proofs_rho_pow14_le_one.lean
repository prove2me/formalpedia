-- Prove2me | solution 1 for Erdos1041.Counterexample.S4Proofs.rho_pow14_le_one
-- status  : ACCEPTED   (prove)
-- author  : @willcook
-- created : 2026-09-27T20:14:49.155777+00:00
-- url     : https://prove2.me/submissions/a97f719a-1e9d-401d-b6cd-1042ac41a858

import Definitions.hex_cb.hex_7a.Def_ErdosProblems_Erdos1041_Counterexample_Defs
import Definitions.hex_62.hex_c1.Def_ErdosProblems_Erdos1041_Counterexample_InstanceCritical
import Theorems.hex_71.hex_45.Thm_Erdos1041_Counterexample_S4Proofs_rho_pos
import Theorems.hex_c0.hex_53.Thm_Erdos1041_Counterexample_S4Proofs_rho_lt_one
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
theorem solution : (ρ : ℝ) ^ 14 ≤ 1 :=
  pow_le_one₀ rho_pos.le rho_lt_one.le
