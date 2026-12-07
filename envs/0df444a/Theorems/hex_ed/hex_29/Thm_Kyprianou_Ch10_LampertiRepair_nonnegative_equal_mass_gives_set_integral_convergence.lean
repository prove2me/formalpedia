-- Prove2me | Theorems.hex_ed.hex_29.Thm_Kyprianou_Ch10_LampertiRepair_nonnegative_equal_mass_gives_set_integral_convergence
-- name    : Kyprianou.Ch10.LampertiRepair.nonnegative_equal_mass_gives_set_integral_convergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T17:21:22.704542+00:00
-- url     : https://prove2.me/theorems/ed29a6f7-8467-555b-afc4-a6876970b8b0
-- title:
--   Convergence of restricted integrals for nonnegative functions of the same mass
-- statement:
--   Integrate the minimum with the limit using domination. Equality of total mass gives convergence in the integral of the absolute difference, which controls every restricted integral.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.nonnegative_equal_mass_gives_set_integral_convergence {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℕ → Ω → ℝ) (f : Ω → ℝ) (hF : ∀ n, Integrable (F n) P) (hf : Integrable f P)
    (hFn : ∀ n w, 0 ≤ F n w) (hfn : ∀ w, 0 ≤ f w)
    (hL : ∀ᵐ w ∂P, Tendsto (fun n => F n w) atTop (𝓝 (f w)))
    (hMean : ∀ n, (∫ w, F n w ∂P) = ∫ w, f w ∂P) (A : Set Ω) :
    Tendsto (fun n => ∫ w in A, F n w ∂P) atTop (𝓝 (∫ w in A, f w ∂P)) := by
  sorry
