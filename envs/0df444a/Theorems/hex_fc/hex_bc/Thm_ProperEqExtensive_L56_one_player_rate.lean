-- Prove2me | Theorems.hex_fc.hex_bc.Thm_ProperEqExtensive_L56_one_player_rate
-- name    : ProperEqExtensive.L56.one_player_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:18:47.818585+00:00
-- url     : https://prove2.me/theorems/fcbcb69c-2ccf-5340-aa4b-1b978ffdfa0e
-- title:
--   Lemma 5.6 for one-player games: $\epsilon$-sequentially proper strategies are $d^3\epsilon$-close to proper equilibria
-- statement:
--   This is the single-player case of Lemma 5.6 of the source, with an explicit linear rate: in a one-player extensive-form game, every $\epsilon$-sequentially proper strategy is within distance $O(\epsilon)$ of an exact proper equilibrium.
--
--   Let $\Gamma$ be an extensive-form game in sequence form with a single player ($n=1$). Let $d=\dim\Gamma$ be the number of the player's sequences, and let $\epsilon>0$. Let $x$ be an $\epsilon$-sequentially proper equilibrium in the sense of LP (4):
--
--   1. $x$ lies in the sequence-form polytope $X$;
--   2. $x[\sigma]\ge(\epsilon/2)^{d}$ for every sequence $\sigma$;
--   3. $x[\sigma]\le\epsilon\,x[\sigma']$ whenever $u^*(\sigma)<u^*(\sigma')$, where $u^*(\sigma)=\max\{\langle u,y\rangle : y\in X,\ y[\sigma]=1\}$.
--
--   Then there is a normal-form proper equilibrium $x^\star$ of $\Gamma$ with
--   $$
--   \|x-x^\star\|_2\;\le\; d^{3}\,\epsilon .
--   $$
--
--   In general, Lemma 5.6 requires $\epsilon$ to be doubly exponentially small, and its proof goes through quantifier elimination over the reals. With one player the utility vector does not depend on the strategy, so the $\epsilon$-sequentially proper set is a polytope. The rate is then linear in $\epsilon$, with a constant polynomial in the size of the game. In particular, the effective form of Lemma 5.6 used for the FIXP$_a$ membership in Theorem 5.7(1) holds for one-player games with a single-exponential threshold.
--
--   **Formalization Note** `Γ.IsEpsSeqProperEqFloor ε x` is condition (1)–(3), `Γ.IsNFProperEqPoint` is a normal-form proper equilibrium in expectation, `Γ.profDist` is the Euclidean distance between profiles, and `Γ.dim` is the total number of sequences.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 5.6 (PDF p. 17), LP (3)-(4) (PDF pp. 9-10), Theorem 4.2 (PDF p. 12).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.L56

open ProperEqExtensive

theorem one_player_rate (Γ : EFG) (hΓ : Γ.n = 1) (ε : ℝ) (hε : 0 < ε) (x : Γ.Profile)
    (hx : Γ.IsEpsSeqProperEqFloor ε x) :
    ∃ xs : Γ.Profile, Γ.IsNFProperEqPoint xs ∧ Γ.profDist x xs ≤ (Γ.dim : ℝ) ^ 3 * ε := by sorry

end ProperEqExtensive.L56
