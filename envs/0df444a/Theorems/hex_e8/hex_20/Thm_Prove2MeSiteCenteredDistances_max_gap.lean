-- Prove2me | Theorems.hex_e8.hex_20.Thm_Prove2MeSiteCenteredDistances_max_gap
-- name    : Prove2MeSiteCenteredDistances.max_gap
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:51:31.662634+00:00
-- url     : https://prove2.me/theorems/e820393a-8dd3-5b17-b6c5-53cb24efb76b
-- title:
--   One-third gap with only site-centered circle caps
-- statement:
--   There exist absolute η > 0 and n₀ such that any n-point planar set with n ≥ n₀ and at most three other sites on every positive-radius circle centered at a site has a site seeing more than (1/3 + η)n distinct positive distances. [Original source](https://users.renyi.hu/~p_erdos/1987-27.pdf#page=2) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/erdos-general-position-pinned-distances/UNRESTRICTED-SOURCES.md)
-- source:
--   Erdős (1987), §1, proposed relaxation after display (4), https://users.renyi.hu/~p_erdos/1987-27.pdf#page=2

import Definitions.hex_44.hex_4f.Def_Prove2MeSiteCenteredDistances

open Prove2MeSiteCenteredDistances

open scoped BigOperators

theorem Prove2MeSiteCenteredDistances.max_gap :
    ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ P : Finset Plane, N ≤ P.card →
      (∀ p ∈ P, ∀ r : ℝ, 0 < r → (P.filter (fun q => dist p q = r)).card ≤ 3) →
      ∃ p ∈ P, (1 / 3 + η) * (P.card : ℝ) < (pinnedCount P p : ℝ) := by sorry
