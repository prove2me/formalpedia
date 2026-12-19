-- Prove2me | Theorems.hex_db.hex_e3.Thm_ProperEqExtensive_Sec2_nfPerfect_not_efpe
-- name    : ProperEqExtensive.Sec2.nfPerfect_not_efpe
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:38:35.443616+00:00
-- url     : https://prove2.me/theorems/dbe3d9a0-0e20-5770-a277-34ec89d2f63b
-- title:
--   A normal-form perfect equilibrium that is not extensive-form perfect (Remark 2.6)
-- statement:
--   Normal-form perfection does not imply extensive-form perfection. Together with the theorem `efpe_not_nfPerfect`, this shows that the extensive-form perfect equilibria (EFPE) and the normal-form perfect equilibria of Remark 2.6 are not nested in either direction. Hence results about the normal-form refinements studied in the paper carry no implications for EFPE.
--
--   **Claim.** There is an extensive-form game $\Gamma$, given in sequence form, and a profile $x^\star$ such that:
--
--   1. $x^\star$ is a normal-form perfect equilibrium point: $x^\star_i=\mathbb E_{s\sim\pi_i}s$ for a perfect equilibrium $\pi$ (Definition 2.5) of the represented normal-form game, whose pure strategies are the pure sequence-form strategies;
--   2. $x^\star$ is not an extensive-form perfect equilibrium (Selten 1975, agent-form trembles).
--
--   A witness is a one-player game. The player first chooses $A$ or $B$, and $B$ pays $1$. After $A$ the player moves again and chooses $a$, which pays $1$, or $b$, which pays $0$. Take $x^\star$ to be the pure plan $Aa$.
--
--   In the normal form, $Aa$ and $B$ are both optimal, so trembling only onto $Ab$ and $B$ makes $Aa$ perfect. In the agent form, the root agent evaluates $A$ under its own later tremble to $b$. That gives $A$ the local value $1-\beta<1$, the value of $B$, so $A$ must be played with vanishing probability.
--
--   **Formalization Note** The game is constructed explicitly in the proof: one player with sequences $\varnothing,A,B,Aa,Ab$. NF perfection of a point is expressed via `NFGame.IsPerfectEq` of `Γ.toVGame.toNF` and `VGame.expect`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Remark 2.6, p. 6 (PDF p. 8): EFPE is 'a distinct notion of perfect refinement ... the results of the present paper do not have any implications for EFPE.' EFPE: Selten 1975; NF perfection: Definition 2.5.

import Mathlib
import Definitions.hex_e5.hex_13.Def_ProperEqExtensive_EFPE

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem nfPerfect_not_efpe :
    ∃ (Γ : EFG) (x : Γ.Profile),
      (∃ π : ∀ i, ↥(Γ.toVGame.V i) → ℝ,
          Γ.toVGame.toNF.IsPerfectEq π ∧ ∀ i, x i = Γ.toVGame.expect π i) ∧
      ¬ Γ.IsExtPerfectEq x := by sorry

end ProperEqExtensive.Sec2
