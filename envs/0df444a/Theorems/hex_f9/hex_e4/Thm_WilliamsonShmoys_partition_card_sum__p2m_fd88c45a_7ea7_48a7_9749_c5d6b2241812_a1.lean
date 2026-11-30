-- Prove2me | Theorems.hex_f9.hex_e4.Thm_WilliamsonShmoys_partition_card_sum__p2m_fd88c45a_7ea7_48a7_9749_c5d6b2241812_a1
-- name    : WilliamsonShmoys.partition_card_sum__p2m_fd88c45a_7ea7_48a7_9749_c5d6b2241812_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-31T21:07:15.598591+00:00
-- url     : https://prove2.me/theorems/f9e492cb-48f2-4892-9337-38d2f2723693
-- title:
--   Cardinality sum of a disjoint cover
-- statement:
--   For a finite pairwise-disjoint family of finite sets covering the finite type V, the sum of their cardinalities equals the cardinality of V.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib

set_option autoImplicit false

theorem WilliamsonShmoys.partition_card_sum__p2m_fd88c45a_7ea7_48a7_9749_c5d6b2241812_a1 {V : Type} [Fintype V] (parts : Finset (Finset V)) (hcover : ∀ v, ∃ s ∈ parts, v ∈ s) (hdisj : ∀ s ∈ parts, ∀ t ∈ parts, s ≠ t → Disjoint s t) : (∑ s ∈ parts, s.card) = Fintype.card V := by sorry
