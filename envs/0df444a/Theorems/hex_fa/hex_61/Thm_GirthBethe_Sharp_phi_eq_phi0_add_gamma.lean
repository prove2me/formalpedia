-- Prove2me | Theorems.hex_fa.hex_61.Thm_GirthBethe_Sharp_phi_eq_phi0_add_gamma
-- name    : GirthBethe.Sharp.phi_eq_phi0_add_gamma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:05:35.511751+00:00
-- url     : https://prove2.me/theorems/fa61a391-f729-4139-b0ce-74e6db305813
-- title:
--   $\Phi-\Phi_0=\frac1g\sum_v\Gamma(p_v)$
-- statement:
--   Let $G=(L\sqcup R,E)$ be a finite bipartite graph, let $g\ge1$ be an integer and $p\in\mathbb R^E$. With local vectors $p_v$, the potentials
--
--   $$\Phi(p)=H_B(p)+\frac2g\sum_{v}F(p_v),\qquad \Phi_0(p)=\frac1g\sum_v H_c(p_v)+\frac{g-2}{2g}\sum_v S(p_v)$$
--
--   (equations (3.1) and (3.5)), where $F$ is the Anari–Rezaei functional, satisfy
--
--   $$\Phi(p)-\Phi_0(p)=\frac1g\sum_{v\in L\sqcup R}\Gamma(p_v),\qquad \Gamma(q)=H(q)-2H_c(q)+2F(q).$$
--
--   This is the decomposition of the potential used in the proof of Proposition 3.3: the girth estimate controls $\Phi_0$ and the permutation estimate controls the $\Gamma$ terms.
--
--   **Formalization Note** The hypothesis $g\ne0$ is needed to divide by $g$.
-- source:
--   Jain–Dong, Optimal girth-dependent bounds for the Bethe approximation of the permanent (STOC 2027 submission #705), §3, equation (3.6), p. 8 (derived from (3.1), (3.5) and (2.1)).

import Mathlib
import Definitions.hex_93.hex_6b.Def_GirthBethe_Sharp_MatchingLaw

open Finset

namespace GirthBethe.Sharp

open scoped Classical in
/-- Equation (3.6): `Φ(p) - Φ₀(p) = (1/g) ∑_v Γ(p_v)` for every `g ≠ 0`. -/
theorem phi_eq_phi0_add_gamma {L R : Type*} [Fintype L] [Fintype R]
    (g : ℕ) (hg : g ≠ 0) (E : Finset (L × R)) (p : Edge E → ℝ) :
    phi g E p = phi0 g E p + (1 / (g : ℝ)) * ∑ v : L ⊕ R, gammaFun (localVec p v) := by sorry

end GirthBethe.Sharp
