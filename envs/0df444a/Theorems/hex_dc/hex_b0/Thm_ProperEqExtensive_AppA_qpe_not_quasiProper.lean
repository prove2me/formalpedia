-- Prove2me | Theorems.hex_dc.hex_b0.Thm_ProperEqExtensive_AppA_qpe_not_quasiProper
-- name    : ProperEqExtensive.AppA.qpe_not_quasiProper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:23:35.058098+00:00
-- url     : https://prove2.me/theorems/dcb0eb8b-1e88-56d6-862c-191c663cfba2
-- title:
--   A quasi-perfect equilibrium that is neither quasi-proper nor normal-form proper
-- statement:
--   Quasi-perfect equilibria strictly contain quasi-proper equilibria, and hence strictly contain normal-form proper equilibria.
--
--   **Claim.** There is an extensive-form game $\Gamma$ and a strategy profile $x$, in sequence form, such that
--
--   1. $x$ is a quasi-perfect equilibrium (QPE) of $\Gamma$,
--   2. $x$ is **not** a quasi-proper equilibrium of $\Gamma$, and
--   3. $x$ is **not** the expected point of any normal-form proper equilibrium of $\Gamma$.
--
--   The source recalls that normal-form proper equilibria refine a subset of the quasi-perfect equilibria known as quasi-proper equilibria. In Appendix A it argues that the inclusion of normal-form proper equilibria in QPEs can be strict: "it suffices to consider normal-form games, where QPEs are equivalent to normal-form perfect equilibria". This theorem makes that argument precise. A normal-form game embeds into an extensive-form game in which each player makes one choice at the root. A normal-form perfect equilibrium that is not proper (Myerson's $3\times3$ example) then gives a QPE of the embedded game that is neither quasi-proper nor normal-form proper. So both inclusions in the chain $\text{NF-proper}\subseteq\text{quasi-proper}\subseteq\text{QPE}$ of Figure 3 cannot both be equalities, and in particular $\text{quasi-proper}\subsetneq\text{QPE}$.
--
--   **Formalization Note** `EFG.IsQuasiPerfectEq` and `EFG.IsQuasiProperEq` are the sequence-form definitions in `Def_ProperEqExtensive_QPE` and `Def_ProperEqExtensive_QuasiProper`. `EFG.IsNFProperEqPoint x` states that $x$ is the expectation of a normal-form proper equilibrium of the induced normal-form game.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 1.2 (Related work), PDF p. 6 ('normal-form proper equilibria refine a subset of quasi-perfect equilibria known as quasi-proper equilibria'); Appendix A, PDF p. 21 ('To see that the inclusion can be strict, it suffices to consider normal-form games, where QPEs are equivalent to normal-form perfect equilibria'); Appendix B, Figure 3.

import Mathlib
import Definitions.hex_df.hex_11.Def_ProperEqExtensive_QPE
import Definitions.hex_40.hex_0e.Def_ProperEqExtensive_QuasiProper

namespace ProperEqExtensive.AppA

open ProperEqExtensive

theorem qpe_not_quasiProper :
    ∃ (Γ : EFG) (x : Γ.Profile), Γ.IsQuasiPerfectEq x ∧ ¬ Γ.IsQuasiProperEq x ∧
      ¬ Γ.IsNFProperEqPoint x := by sorry

end ProperEqExtensive.AppA
