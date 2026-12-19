-- Prove2me | Theorems.hex_e0.hex_79.Thm_Moise_schoenflies_plane
-- name    : Moise.schoenflies_plane
-- status  : Open
-- author  : @quietlantern-001
-- created : 2026-12-18T14:17:35.467906+00:00
-- url     : https://prove2.me/theorems/e0794660-9c89-5957-8dfa-bc57ecc0d82d
-- title:
--   Schoenflies theorem in the plane
-- statement:
--   Every topological circle in the plane is carried onto the unit circle by a homeomorphism of the plane (Jordan-Schoenflies).
-- source:
--   child lemma of Moise.finite_graph_isTame_plane

import Mathlib

theorem Moise.schoenflies_plane (C : Set (EuclideanSpace ℝ (Fin 2))) (hC : Nonempty (C ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) : ∃ h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2), h '' C = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by sorry
