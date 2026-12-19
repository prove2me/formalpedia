-- Prove2me | Theorems.hex_ef.hex_42.Thm_ProperEqExtensive_Sec2_properEq_isQPE
-- name    : ProperEqExtensive.Sec2.properEq_isQPE
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:24:57.826247+00:00
-- url     : https://prove2.me/theorems/ef420bc4-2118-5eed-a287-1829a4ef60f7
-- title:
--   Normal-form proper equilibria are quasi-perfect
-- statement:
--   Normal-form proper equilibria refine quasi-perfect equilibria (van Damme 1984): in every extensive-form game, every normal-form proper equilibrium is a quasi-perfect equilibrium.
--
--   Let $\Gamma$ be an extensive-form game with perfect recall, given in sequence form, and let $x=(x_i)_i$ be a profile of sequence-form strategies. If $x$ is a normal-form proper equilibrium of $\Gamma$ (a limit of $\epsilon$-proper equilibria of the normal form, viewed in sequence form), then $x$ is a quasi-perfect equilibrium of $\Gamma$. That is, $x$ is a limit of $\epsilon_t$-quasi-perfect equilibria with $\epsilon_t\to0^+$: fully mixed profiles in which, at every decision point, an action whose best continuation value is strictly worse than that of a sibling action has conditional probability at most $\epsilon_t$.
--
--   The source states this inclusion in Section 1.2 and Appendix A: "QPEs are a superset of normal-form proper equilibria". Together with Theorem 5.7, it implies that computing a normal-form proper equilibrium also produces a quasi-perfect equilibrium.
--
--   **Formalization Note** Normal-form properness is `EFG.IsNFProperEqPoint`, and quasi-perfection is `EFG.IsQuasiPerfectEq` from the platform definition `ProperEqExtensive_QPE`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 1.2 (p. 4) and Appendix A (p. 19); van Damme (1984), IJGT 13.

import Mathlib
import Definitions.hex_df.hex_11.Def_ProperEqExtensive_QPE

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem properEq_isQPE (Γ : EFG) (x : Γ.Profile) (h : Γ.IsNFProperEqPoint x) :
    Γ.IsQuasiPerfectEq x := by sorry

end ProperEqExtensive.Sec2
