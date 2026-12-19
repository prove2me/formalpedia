-- Prove2me | Theorems.hex_e5.hex_1c.Thm_ProperEqExtensive_PPE_potential_unique
-- name    : ProperEqExtensive.PPE.potential_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:36:28.194686+00:00
-- url     : https://prove2.me/theorems/e51c35c3-213d-5c5c-aa2c-ff528192b03b
-- title:
--   Exact potentials are unique up to an additive constant
-- statement:
--   Let $\Gamma$ be an extensive-form game, and let $\Phi$ and $\Psi$ both be exact potentials on pure profiles. That is, for every player $i$, pure profile $s$ and pure deviation $a$,
--
--   $$u_i(a,s_{-i})-u_i(s)=\Phi(a,s_{-i})-\Phi(s)=\Psi(a,s_{-i})-\Psi(s).$$
--
--   Then the two potentials differ by a constant: there is $c\in\mathbb R$ with
--
--   $$\Phi(s)=\Psi(s)+c\qquad\text{for every pure profile } s .$$
--
--   Exact potentials are therefore unique up to an additive constant (Monderer and Shapley). Any two pure profiles are joined by a path of unilateral deviations along which $\Phi-\Psi$ is constant. As a consequence, the potential-maximizing profiles and the improvement structure used for potential games in Theorem 5.7 do not depend on which potential is chosen.
--
--   **Formalization Note** The potential identity is stated exactly as in `EFG.IsPotential`, for both $\Phi$ and $\Psi$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 5 (Theorem 5.7, exact potential games); Monderer-Shapley 1996, Lemma 2.7.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.PPE

open ProperEqExtensive

theorem potential_unique (Γ : EFG) (Φ Ψ : (∀ i, ↥((Γ.T i).pure)) → ℝ)
    (hΦ : ∀ (i : Fin Γ.n) (s : ∀ i, ↥((Γ.T i).pure)) (a : ↥((Γ.T i).pure)),
      Γ.toVGame.toNF.u i (Function.update s i a) - Γ.toVGame.toNF.u i s =
        Φ (Function.update s i a) - Φ s)
    (hΨ : ∀ (i : Fin Γ.n) (s : ∀ i, ↥((Γ.T i).pure)) (a : ↥((Γ.T i).pure)),
      Γ.toVGame.toNF.u i (Function.update s i a) - Γ.toVGame.toNF.u i s =
        Ψ (Function.update s i a) - Ψ s) :
    ∃ c : ℝ, ∀ s, Φ s = Ψ s + c := by sorry

end ProperEqExtensive.PPE
