-- Prove2me | Theorems.hex_df.hex_21.Thm_ExPostPrivacy_paths
-- name    : ExPostPrivacy.paths
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:51:19.986364+00:00
-- url     : https://prove2.me/theorems/df2188f5-cdda-5029-b76a-0de778ec8cde
-- title:
--   Existence of both noise processes
-- statement:
--   For every dimension and positive nonincreasing schedule there exist probability measures with the specified Laplace and Brownian increments.
-- source:
--   Ligett et al. https://arxiv.org/pdf/1705.10829 Algorithm 1, Whitehouse et al. https://arxiv.org/pdf/2206.07234 §§3–4, consistency exercise

import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem paths (d : ℕ) (g : Schedule) :
    (∃ μ : Measure (Trace d), LaplacePath g μ) ∧
    (∃ ν : Measure (Trace d), BrownianPath g ν) := by sorry

end ExPostPrivacy
