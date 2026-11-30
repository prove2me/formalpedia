-- Prove2me | Theorems.hex_e8.hex_07.Thm_CorrelatedAuctionComplexity_Main_hard_family
-- name    : CorrelatedAuctionComplexity.Main.hard_family
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:58:09.554422+00:00
-- url     : https://prove2.me/theorems/e8071491-a042-5d74-a1ce-84e98097d410
-- title:
--   The circuit HDFPA lies in the hard family
-- statement:
--   Let $C$ be a well-formed simplified generalized circuit with $n\ge1$ nodes and let $H$ be the HDFPA constructed from $C$ in Section 4.2 (with $\Lambda=40$). Then $H$ belongs to the hard family used in Section 5.1:
--
--   1. $H$ is well formed with bids and values in $[0,4]$: it has at least one bidder, $0$ is a bid, every hyperedge is nonempty with positive weight, and every bidder lies in some hyperedge;
--   2. the bid set is $B=\{0,1\}$;
--   3. every value lies in $\{1/2,2,3,4\}$;
--   4. every hyperedge has at most four participants.
--
--   These are exactly the properties of the hard HDFPA instances on which the reduction to DFPA with correlated priors (Section 5.1) operates.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1 (STOC 2027 #324), Section 4.1, p. 12 and Section 5.1 conditions (a)–(b), p. 21

import Definitions.hex_92.hex_9c.Def_CorrelatedAuctionComplexity_Main_GeneralizedCircuit
import Definitions.hex_95.hex_73.Def_CorrelatedAuctionComplexity_Main_AuctionTransforms

set_option autoImplicit false

namespace CorrelatedAuctionComplexity.Main

theorem hard_family (C : GeneralizedCircuit) (hC : C.WellFormed) (hn : 0 < C.n) :
    HardFamily C.hardHDFPA := by sorry

end CorrelatedAuctionComplexity.Main
