-- Prove2me | Theorems.hex_e8.hex_c0.Thm_ProperEqExtensive_Sec21_nfProperEqPoint_mem
-- name    : ProperEqExtensive.Sec21.nfProperEqPoint_mem
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:37:15.47073+00:00
-- url     : https://prove2.me/theorems/e8c0f00e-61bf-5d7c-8cb9-767cbb15d2a5
-- title:
--   Normal-form proper equilibria of extensive-form games are sequence-form strategy profiles
-- statement:
--   Let $\Gamma$ be an extensive-form game in sequence form. Player $i$ has sequence-form polytope $X_i$ and pure sequence-form strategies $S_i\subset\{0,1\}^{\Sigma_i}$, the $0/1$ points of $X_i$. In Section 2.1 the game is viewed as a polytope game with vertex sets $S_i$. A normal-form proper equilibrium of $\Gamma$ is a profile $x$ with $x_i=\mathbb E_{s\sim\pi_i}[s]$, where $\pi$ is a proper equilibrium of the induced normal-form game over pure strategies.
--
--   Every such point is a sequence-form strategy profile:
--
--   $$x_i\in X_i\qquad\text{for every player } i .$$
--
--   Indeed, $X_i$ is convex (it is cut out by linear equalities and inequalities) and contains every pure strategy, so it contains $\operatorname{conv}S_i$, which contains $x_i$. This places normal-form proper equilibria of extensive-form games inside the sequence-form strategy space, where Section 4 compares them with sequentially proper equilibria.
--
--   **Formalization Note** The notion is `EFG.IsNFProperEqPoint`, and the polytope is `TFDP.seqPoly`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.1, pp. 4-5 (PDF pp. 6-7): sequence-form polytope X_i, pure strategies as its 0/1 points, normal-form proper equilibria as expected points.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive

theorem nfProperEqPoint_mem (Γ : EFG) (x : Γ.Profile) (hx : Γ.IsNFProperEqPoint x) :
    ∀ i, x i ∈ (Γ.T i).seqPoly := by sorry

end ProperEqExtensive.Sec21
