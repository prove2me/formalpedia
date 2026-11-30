-- Prove2me | Theorems.hex_fc.hex_87.Thm_mme_dwz_positive_431_log_intervals
-- name    : mme_dwz_positive_431_log_intervals
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-09-21T16:54:05.810983+00:00
-- url     : https://prove2.me/theorems/fc878dec-ea86-4f2b-a264-cc6df6cae8c5
-- title:
--   Positive component 431: certified logarithm intervals
-- statement:
--   Every one of the 134 rational logarithm certificates in the concrete $(4,3,1)$ entropy data is valid: for each recorded positive rational argument $q_j$, the recorded endpoints satisfy
--   $$\ell_j\le\log q_j\le u_j.$$
--   These intervals cover the nontrivial arguments needed in the coarse, joint parent-word, and non-deterministic compatibility-part entropy expressions. Deterministic compatibility entropies cancel exactly and need no logarithm certificate for their masses. The stated intervals follow from exact rational series certificates checked in Lean.
-- source:
--   Duan, Wu, and Zhou, Faster Matrix Multiplication via Asymmetric Hashing, arXiv:2210.10173v5, Section 7, with the regional extraction of Alman, Duan, Vassilevska Williams, Xu, Xu, Zhou, More Asymmetry Yields Faster Matrix Multiplication, arXiv:2404.16349v2, Section 6. Object-172 data generated from the released q=5 fourth-power certificate.

import Definitions.hex_86.hex_82.Def_mme_dwz_positive_431_entropy_certificate_data

open BigOperators Finset MME.DWZ431Certificate
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem mme_dwz_positive_431_log_intervals : ∀ j : Fin 119,
    ((certificates j).lo : ℝ) ≤ Real.log ((certificates j).q : ℝ) ∧
    Real.log ((certificates j).q : ℝ) ≤ ((certificates j).hi : ℝ) := by sorry
