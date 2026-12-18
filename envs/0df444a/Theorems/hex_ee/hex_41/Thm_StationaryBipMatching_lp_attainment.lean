-- Prove2me | Theorems.hex_ee.hex_41.Thm_StationaryBipMatching_lp_attainment
-- name    : StationaryBipMatching.lp_attainment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:09:47.804669+00:00
-- url     : https://prove2.me/theorems/ee41e691-33ab-5060-af9b-7cc4a874b2e5
-- title:
--   Both tightened matching LPs attain their optima
-- statement:
--   In any finite stationary bipartite market there exist feasible solutions $x_{\rm off}$ and $x_{\rm on}$ attaining the respective maxima:
--   $$
--   \mathrm{LP\text{-}Gain}(x_{\rm off})=\mathrm{OPT}(\mathrm{TLP}_{\rm off}),\qquad
--   \mathrm{LP\text{-}Gain}(x_{\rm on})=\mathrm{OPT}(\mathrm{TLP}_{\rm on}).
--   $$
--   This supplies the optimal inputs used by the two correlated-proposal policies, including markets with an empty side.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, https://arxiv.org/pdf/2411.08218v1, p. 5, constraints (1)–(4) and Claim 2.2; Appendix E.1, p. 43, constraints (54)–(56) and Algorithm 3, line 1.

import Definitions.hex_13.hex_cf.Def_StationaryBipMatching_LP

open StationaryBipMatching Set Finset

theorem StationaryBipMatching.lp_attainment {m k : ℕ} (M : Market m k) :
    (∃ x, M.IsTLPoffOptimal x) ∧ (∃ x, M.IsTLPonOptimal x) := by sorry
