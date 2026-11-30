-- Prove2me | Theorems.hex_f8.hex_e6.Thm_CorrelatedAuctionComplexity_Main_shifted_transfer
-- name    : CorrelatedAuctionComplexity.Main.shifted_transfer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:58:09.622656+00:00
-- url     : https://prove2.me/theorems/f8e64150-7eb0-52fc-acad-15b31f6b3fe6
-- title:
--   MBNE of the shifted DFPA give NE of the HDFPA (Section 5.1)
-- statement:
--   Let $H=(N,\{0,1\},v,E)$ be an HDFPA of the hard family (values in $\{1/2,2,3,4\}$, bids $\{0,1\}$, hyperedges of size at most $4$, well formed in $[0,4]$), and let $A_H$ be the shifted DFPA of Section 5.1: bidders $x_i$ ($i\in N$) and $50$ dummy bidders, bids $\{0,1,2\}$, one prior point of mass proportional to $w_e$ for every merged hyperedge $e=(S,w_e)$ in which $x_i$ has value $v_i+1$ for $i\in S$ and all others value $0$, and one point of mass proportional to $W_i$ for every bidder with $v_i=1/2$ in which only $x_i$ has nonzero value $3/2$.
--
--   Let $\varepsilon\ge0$ and let $\beta$ be an $\varepsilon$-approximate MBNE of $A_H$. Define $\sigma$ by $\sigma_i(1)=\beta_{x_i}(v_i+1)(2)$ and $\sigma_i(0)=1-\sigma_i(1)$. Then $\sigma$ is a $121\varepsilon$-NE of $H$:
--   $$U_i(\sigma)\ge U_i(b,\sigma_{-i})-121\,\varepsilon\,W_i\qquad(i\in N,\ b\in\{0,1\},\ b\le v_i).$$
--
--   The proof combines Lemma 17 (a bidder with value $v_i+1$ bids $0$ with probability at most $10\varepsilon$) with the observation that, once these zero bids are moved to $1$, the shifted auctions reproduce the auctions of $H$ exactly.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1 (STOC 2027 #324), Section 5.1, proof of PPAD-hardness of Theorem 1, pp. 22–23 (with Lemma 17)

import Definitions.hex_95.hex_73.Def_CorrelatedAuctionComplexity_Main_AuctionTransforms

set_option autoImplicit false

namespace CorrelatedAuctionComplexity.Main

theorem shifted_transfer {N : Type} [Fintype N] [DecidableEq N]
    (H : HDFPA N) (hH : HardFamily H) (ε : ℝ) (hε : 0 ≤ ε)
    (β : (shiftedDFPA H).Profile) (hβ : (shiftedDFPA H).IsMBNE ε β) :
    H.IsNE (121 * ε) (pullBackShifted H β) := by sorry

end CorrelatedAuctionComplexity.Main
