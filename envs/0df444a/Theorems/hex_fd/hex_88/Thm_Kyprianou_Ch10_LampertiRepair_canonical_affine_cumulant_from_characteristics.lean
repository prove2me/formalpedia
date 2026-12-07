-- Prove2me | Theorems.hex_fd.hex_88.Thm_Kyprianou_Ch10_LampertiRepair_canonical_affine_cumulant_from_characteristics
-- name    : Kyprianou.Ch10.LampertiRepair.canonical_affine_cumulant_from_characteristics
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T18:50:23.212632+00:00
-- url     : https://prove2.me/theorems/fd885546-c94b-5d8c-9842-c890514bd176
-- title:
--   The positive characteristics determine the canonical affine population transform
-- statement:
--   Use the characteristic solution at unit mass and extend to every starting mass, with a coherent canonical cumulant.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.canonical_affine_cumulant_from_characteristics (F : Time → Time → Time → ℝ) (ψ : ℝ → ℝ)
    (hF : ∀ x t : Time, Continuous (F x t) ∧ Antitone (F x t) ∧ ∀ q, F x t q ∈ Icc 0 1)
    (hZero : ∀ t q, F 0 t q = 1)
    (hFlow : ∀ q H : ℝ, 0 < q → 0 ≤ H →
      ∃ y : ℝ → ℝ, y 0 = q ∧ ∀ t ∈ Icc 0 H, 0 < y t ∧
        HasDerivWithinAt y (-(ψ (y t))) (Icc 0 H) t)
    (hChar : ∀ (x : Time), 0 < x → ∀ (q T H : ℝ), 0 < q → 0 ≤ T → T < H →
      ∀ y : ℝ → ℝ, y 0 = q →
      (∀ t ∈ Icc 0 H, 0 < y t ∧ HasDerivWithinAt y (-(ψ (y t))) (Icc 0 H) t) →
      F x (Real.toNNReal T) (Real.toNNReal q) = Real.exp (-(y T*(x : ℝ)))) :
    let U (t : ℝ) (q : Time) := -Real.log (F 1 (Real.toNNReal t) q)
    (∀ t : ℝ, Continuous (U t) ∧ Monotone (U t) ∧ ∀ q, 0 ≤ U t q) ∧
    (∀ x t q : Time, F x t q = Real.exp (-(U (t : ℝ) q*(x : ℝ)))) ∧
    (∀ q : Time, 0 < q → U 0 q = (q : ℝ) ∧
      ∀ t ≥ 0, HasDerivWithinAt (fun s => U s q) (-(ψ (U t q))) (Ici 0) t) := by
  sorry
