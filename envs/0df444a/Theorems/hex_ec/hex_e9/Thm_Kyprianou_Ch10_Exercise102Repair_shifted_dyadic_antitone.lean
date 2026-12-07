-- Prove2me | Theorems.hex_ec.hex_e9.Thm_Kyprianou_Ch10_Exercise102Repair_shifted_dyadic_antitone
-- name    : Kyprianou.Ch10.Exercise102Repair.shifted_dyadic_antitone
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:01:05.667591+00:00
-- url     : https://prove2.me/theorems/ece927a6-4392-5f6a-94a0-d47af7b93072
-- title:
--   The strictly upper shifted dyadic observations decrease
-- statement:
--   The ceiling at twice the argument does not exceed twice the old ceiling.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch10.Exercise102Repair.shifted_dyadic_antitone (t : ℝ≥0) :
    Antitone (fun n : ℕ => ((Nat.ceil (t * (2 : ℝ≥0)^n) : ℝ≥0)+1)/(2 : ℝ≥0)^n) := by sorry
