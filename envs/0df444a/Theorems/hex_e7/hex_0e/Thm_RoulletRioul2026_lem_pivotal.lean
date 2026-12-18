-- Prove2me | Theorems.hex_e7.hex_0e.Thm_RoulletRioul2026_lem_pivotal
-- name    : RoulletRioul2026.lem_pivotal
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T16:51:03.650174+00:00
-- url     : https://prove2.me/theorems/e70e1169-9d75-528a-a6b3-e96118968e13
-- title:
--   Lemma 1: the pivotal lemma
-- statement:
--   For phi continuous and strictly decreasing on [0, 1], C^2 on (0, 1) with phi' < 0: all maps x -> phi(eta phi^-1(x)), eta in (0, 1), are convex (strictly convex) on [phi(1), phi(0)] if and only if the elasticity is nondecreasing (strictly increasing) on (0, 1).
-- source:
--   A. Roullet and O. Rioul, A Disproof of the Jog-Anantharam Conjecture on Mrs. Gerber's Lemma, arXiv:2612.21934 (2026), Lemma 1

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib

namespace RoulletRioul2026

open Real Set Filter Topology

theorem lem_pivotal (φ : ℝ → ℝ) (hc : ContinuousOn φ (Icc 0 1)) (hd : StrictAntiOn φ (Icc 0 1))
    (h2 : ContDiffOn ℝ 2 φ (Ioo 0 1)) (hneg : ∀ θ ∈ Ioo (0 : ℝ) 1, deriv φ θ < 0) :
    ((∀ η ∈ Ioo (0 : ℝ) 1, ConvexOn ℝ (Icc (φ 1) (φ 0))
        (fun x => φ (η * Function.invFunOn φ (Icc 0 1) x))) ↔
      MonotoneOn (elasticity φ) (Ioo 0 1)) ∧
    ((∀ η ∈ Ioo (0 : ℝ) 1, StrictConvexOn ℝ (Icc (φ 1) (φ 0))
        (fun x => φ (η * Function.invFunOn φ (Icc 0 1) x))) ↔
      StrictMonoOn (elasticity φ) (Ioo 0 1)) := by
  sorry

end RoulletRioul2026
