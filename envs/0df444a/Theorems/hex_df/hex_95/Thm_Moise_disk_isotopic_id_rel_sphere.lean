-- Prove2me | Theorems.hex_df.hex_95.Thm_Moise_disk_isotopic_id_rel_sphere
-- name    : Moise.disk_isotopic_id_rel_sphere
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:16:10.900048+00:00
-- url     : https://prove2.me/theorems/df9533c1-5842-58e2-b745-aed580fdde69
-- title:
--   Alexander's trick on the closed unit disk
-- statement:
--   Every homeomorphism $h : \overline{B}(0,1) \to \overline{B}(0,1)$ of the closed unit disk in $\mathbb{R}^2$ that fixes $S^1$ pointwise is isotopic to the identity relative to $S^1$.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 11, Theorem 1 (J. W. Alexander), p. 81.

import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Moise

theorem disk_isotopic_id_rel_sphere
    (h : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
         Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hbdry : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      h ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = ⟨x.1, Metric.sphere_subset_closedBall x.2⟩) :
    ∃ H : Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Continuous H ∧
      (∀ x, H (⟨0, by norm_num⟩, x) = x) ∧
      (∀ x, H (⟨1, by norm_num⟩, x) = h x) ∧
      (∀ t : Set.Icc (0 : ℝ) 1,
        Function.Bijective (fun x => H (t, x))) ∧
      (∀ (t : Set.Icc (0 : ℝ) 1) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
        H (t, ⟨x.1, Metric.sphere_subset_closedBall x.2⟩) =
          ⟨x.1, Metric.sphere_subset_closedBall x.2⟩) := by sorry

end Moise
