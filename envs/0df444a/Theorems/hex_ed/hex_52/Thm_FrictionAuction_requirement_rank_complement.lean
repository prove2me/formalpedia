-- Prove2me | Theorems.hex_ed.hex_52.Thm_FrictionAuction_requirement_rank_complement
-- name    : FrictionAuction.requirement_rank_complement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:21:26.584921+00:00
-- url     : https://prove2.me/theorems/ed528de8-ef3e-5b12-8552-341f80618a6e
-- title:
--   Requirement as a difference of minimal-demand ranks
-- statement:
--   For buyer $i$ at a nonnegative price vector $p$, let $\mu_i(S;p)$ be the minimum quantity demanded from a set $S$ of goods, and let $\check\rho_i(S;p)$ be the maximum quantity on $S$ among componentwise minimal demanded bundles. If $M$ is the full set of goods, then
--   $$\mu_i(S;p)=\check\rho_i(M;p)-\check\rho_i(M\setminus S;p).$$
--
--   The identity expresses the lower demand bound on a set in terms of upper bounds for minimal demand. It converts over-demand comparisons into rank minimization.
-- source:
--   Oki and Sato, arXiv:2604.10563v3, Section 2.3, p. 7, equation (2), https://arxiv.org/pdf/2604.10563v3

import Definitions.hex_62.hex_3a.Def_FrictionAuction_Market
open FrictionAuction Finset

theorem FrictionAuction.requirement_rank_complement {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : 0 ≤ p) (i : N) (S : Finset M) :
    req mk i S p = rankMin mk i univ p - rankMin mk i (univ \ S) p := by sorry
