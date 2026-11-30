-- Prove2me | Theorems.hex_e9.hex_c9.Thm_CorrelatedAuctionComplexity_Main_MemL_spec_answer
-- name    : CorrelatedAuctionComplexity.Main.MemL.spec_answer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:31:52.864125+00:00
-- url     : https://prove2.me/theorems/e9c9f3ce-c8fc-4fe0-ac86-86e74a409f25
-- title:
--   Approximate fixed points of the cube map give approximate equilibria
-- statement:
--   Let $s$ encode a well-formed DFPA $A$ and $\varepsilon>0$. If a grid point $z$ satisfies
--   $$\|T_s z-z\|_\infty\le\frac{(D+1)D\,(2(D+1)(1+L)+2)}{M},$$
--   then the normalised profile $\rho(z)$ is legal and is an $\varepsilon$-approximate mixed Bayes–Nash equilibrium of $A$: for all $i$, $v$ and bids $b$ (including overbids) the conditional utility of deviating to $b$ exceeds the equilibrium utility by at most $\varepsilon$; moreover its encoding is a valid answer of the search problem.
--
--   This is the Etessami–Yannakakis step: a weak approximate fixed point of Nash's map is an approximate equilibrium.
--
--   **Formalization Note** The list-level objects are those of the definition `CorrelatedAuctionComplexity_Main_MemL`; a DFPA instance is read from the packed natural-number list `nsOf s` of its binary encoding $s$.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1, Section 4.7, proof of Lemma 16, and Definition 3 ($\varepsilon$-approximate MBNE)

import Definitions.hex_25.hex_a8.Def_CorrelatedAuctionComplexity_Main_MemL

set_option autoImplicit false

namespace CorrelatedAuctionComplexity.Main.MemL

theorem spec_answer (ε : ℚ) (hε : 0 < ε) (s : List Bool) (hs : (dAuctionSearch ε).valid s)
    (z : List ℚ) (hz : z.length = dimOf s)
    (hgrid : ∀ i < dimOf s, ∃ l : ℕ, l ≤ MOf ε s ∧
      z.getD i 0 = min 1 (((dimOf s : ℚ) + 1) * (l : ℚ) / (MOf ε s : ℚ)))
    (hclose : ∀ i < dimOf s, |(cubeMap ε s z).getD i 0 - z.getD i 0| ≤
      ((dimOf s : ℚ) + 1) * ((dimOf s : ℚ) * (2 * ((dimOf s : ℚ) + 1) * (1 + LOf ε s) + 2)) / (MOf ε s : ℚ)) :
    (dAuctionSearch ε).answer s (ansOf ε s z) := by sorry

end CorrelatedAuctionComplexity.Main.MemL
