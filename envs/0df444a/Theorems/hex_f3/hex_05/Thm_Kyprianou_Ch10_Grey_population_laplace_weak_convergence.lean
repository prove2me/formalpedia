-- Prove2me | Theorems.hex_f3.hex_05.Thm_Kyprianou_Ch10_Grey_population_laplace_weak_convergence
-- name    : Kyprianou.Ch10.Grey.population_laplace_weak_convergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T16:50:25.41918+00:00
-- url     : https://prove2.me/theorems/f305674d-3f63-5a15-9f39-f6d82704f07a
-- title:
--   Convergence of positive population Laplace transforms determines weak convergence
-- statement:
--   Apply compact moment convergence to the injective unit Laplace kernel and exclude infinite mass from the small-parameter limit.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.population_laplace_weak_convergence {ι : Type} (P : ι → ProbabilityMeasure Mass) (l : Filter ι) [NeBot l]
    (L : Time → Mass)
    (hL : ∀ θ : Time, 0 < θ →
      Tendsto (fun t => ∫⁻ z, expNegMass θ z ∂(P t : Measure Mass)) l (nhds (L θ)))
    (h0 : Tendsto L (nhdsWithin (0 : Time) (Ioi 0)) (nhds 1)) :
    ∃ Q : ProbabilityMeasure Mass, Tendsto P l (nhds Q) ∧ (Q : Measure Mass) {⊤} = 0 ∧
      ∀ θ : Time, 0 < θ → (∫⁻ z, expNegMass θ z ∂(Q : Measure Mass)) = L θ := by sorry
