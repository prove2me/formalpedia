-- Prove2me | Theorems.hex_fb.hex_45.Thm_ProperEqExtensive_AppA_nearQPE_reduces_nearPE
-- name    : ProperEqExtensive.AppA.nearQPE_reduces_nearPE
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:22:19.732306+00:00
-- url     : https://prove2.me/theorems/fb45f15e-8b07-59a2-a669-d228ca8e9d07
-- title:
--   Near-QPE reduces to near-proper equilibrium computation in extensive-form games
-- statement:
--   Computing a $\delta$-near quasi-perfect equilibrium of an extensive-form game polynomial-time reduces to computing a $\delta$-near normal-form proper equilibrium, for every class of games.
--
--   Fix a class $\mathcal C$ of extensive-form games. Consider the two search problems whose instances are a game $\Gamma\in\mathcal C$ and a rational precision $\delta>0$:
--
--   1. **near-QPE:** output a rational profile $x$ with $\|x-x^*\|_2\le\delta$ for some quasi-perfect equilibrium $x^*$ of $\Gamma$;
--   2. **near-proper:** output a rational profile $x$ with $\|x-x^*\|_2\le\delta$ for some normal-form proper equilibrium $x^*$ of $\Gamma$.
--
--   Then the near-QPE problem polynomial-time reduces to the near-proper problem: the instance is passed unchanged, and every answer to the near-proper problem is an answer to the near-QPE problem.
--
--   This is one direction of the last sentence of Appendix A of the source: "In light of our results, computing a normal-form proper equilibrium is polynomial-time equivalent to computing a quasi-perfect equilibrium." It rests on van Damme's theorem that normal-form proper equilibria refine quasi-perfect equilibria ("Normal-form proper equilibria refine quasi-perfect equilibria [van Damme, 1984], so from a worst-case perspective, one should always strive for computing a normal-form proper equilibrium").
--
--   **Formalization Note** Quasi-perfect equilibria are `EFG.IsQuasiPerfectEq` from the platform definition `ProperEqExtensive_QPE`; `SearchReduces` and `nearPEProblem` are as in `ProperEqExtensive_Cx` and `ProperEqExtensive_Seq`. The near-QPE problem is written out in the statement with the same input format and the same convention that malformed inputs accept every answer.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Appendix A, p. 19 (PDF p. 21), last paragraph ('computing a normal-form proper equilibrium is polynomial-time equivalent to computing a quasi-perfect equilibrium').

import Mathlib
import Definitions.hex_df.hex_11.Def_ProperEqExtensive_QPE

namespace ProperEqExtensive.AppA

open ProperEqExtensive

theorem nearQPE_reduces_nearPE (C : EFG → Prop) :
    SearchReduces
      (fun c => {y | (¬ ∃ (Γ : EFG) (δ : ℚ), C Γ ∧ 0 < δ ∧ c = Γ.enc ++ encRat δ) ∨
        ∃ (Γ : EFG) (δ : ℚ), C Γ ∧ 0 < δ ∧ c = Γ.enc ++ encRat δ ∧
          ∃ x : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ, y = Γ.encProfile x ∧
            ∃ xs : Γ.Profile, Γ.IsQuasiPerfectEq xs ∧ Γ.profDist (Γ.ofRat x) xs ≤ δ})
      (nearPEProblem C) := by sorry

end ProperEqExtensive.AppA
