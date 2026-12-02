-- Prove2me | Theorems.hex_ee.hex_0f.Thm_HKOT23_GKKT_quarter_separated_card
-- name    : HKOT23.GKKT.quarter_separated_card
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:19:22.693576+00:00
-- url     : https://prove2.me/theorems/ee0f0a9a-e89e-59eb-9385-ac71f6ebd19e
-- title:
--   A quarter-separated subset of a finite-dimensional unit ball has bounded size
-- statement:
--   Let $E$ be a finite-dimensional real normed space, and let $s\subseteq E$ be finite. Assume $\|c\|\le1$ for every $c\in s$ and $\|c-d\|\ge1/4$ whenever $c,d\in s$ are distinct. Then
--   $$|s|\le9^{\dim_{\mathbb R}E}.$$
--
--   This volumetric packing estimate bounds the cardinality of the quarter-net used to pass from scalar to operator concentration.
-- source:
--   Local proved source: [Solutions/HKOT23SphereNet.lean, lines 9–56](/home/krivi/internship/lean/Solutions/HKOT23SphereNet.lean:9) (source module Solutions.HKOT23SphereNet). Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
set_option autoImplicit false
open MeasureTheory Metric Module
open scoped Function ENNReal
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.quarter_separated_card {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (s : Finset E) (hs : ∀ c ∈ s, ‖c‖ ≤ 1)
    (h : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → 1/4 ≤ ‖c-d‖) :
    s.card ≤ 9^finrank ℝ E := by sorry
