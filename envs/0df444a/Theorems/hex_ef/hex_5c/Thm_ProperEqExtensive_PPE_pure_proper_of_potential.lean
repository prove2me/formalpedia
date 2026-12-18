-- Prove2me | Theorems.hex_ef.hex_5c.Thm_ProperEqExtensive_PPE_pure_proper_of_potential
-- name    : ProperEqExtensive.PPE.pure_proper_of_potential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:44:08.977382+00:00
-- url     : https://prove2.me/theorems/ef5cdb2a-3d8a-54ed-bdef-5f3a0886d1f0
-- title:
--   Every finite potential game has a pure proper equilibrium
-- statement:
--   Let $G$ be a finite normal-form game with player set $\iota$, nonempty finite pure-strategy sets $S_i$ and utilities $u_i$. Suppose $G$ is an exact potential game: there is a function $\Phi$ on pure profiles such that every unilateral deviation changes the deviator's utility exactly as it changes the potential,
--
--   $$u_i(a,s_{-i})-u_i(s)=\Phi(a,s_{-i})-\Phi(s)\qquad\text{for all } i,\ s,\ a\in S_i.$$
--
--   Then $G$ has a **pure** proper equilibrium: there is a pure profile $s^\ast$ such that the profile of point masses $(\mathbf 1_{s^\ast_i})_i$ is a limit of $\varepsilon^{(t)}$-proper equilibria with $\varepsilon^{(t)}\to0^+$.
--
--   This is the existence statement behind part (3) of Theorem 5.7 (the PLS membership for potential games), which the paper derives from the framework of Anagnostides et al. (2025). Because a pure proper equilibrium exists, an exact proper equilibrium of a potential game can be represented with no precision issues at all: it is a vertex of the strategy space. Applied to an extensive-form game whose normal form is a potential game, it yields a proper equilibrium that is a pure sequence-form strategy profile.
--
--   **Formalization Note** Proper equilibria are `NFGame.IsProperEq` (Definition 2.5), and pure strategies are embedded via `pureMixed`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7(3) and its proof, p. 15–16 (PDF p. 17–18): '(3) PLS for potential games' follows 'from Lemma 5.4, and the framework of Anagnostides et al. [2025]' (arXiv:2511.03968, Theorem 4.2: pure proper equilibria of potential games); Definitions 2.4–2.5.

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.PPE

open ProperEqExtensive NFGame Classical

theorem pure_proper_of_potential {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) [∀ i, Nonempty (S i)]
    (hpot : ∃ Φ : (∀ i, S i) → ℝ, ∀ i s a,
      G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s) :
    ∃ s : ∀ i, S i, G.IsProperEq (fun i => pureMixed (s i)) := by sorry

end ProperEqExtensive.PPE
