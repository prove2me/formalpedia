-- Prove2me | Theorems.hex_e8.hex_9c.Thm_ProperEqExtensive_Sec2_nash_not_perfectEq
-- name    : ProperEqExtensive.Sec2.nash_not_perfectEq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:55:34.337728+00:00
-- url     : https://prove2.me/theorems/e89c6ddc-656a-5ccd-8f02-b3a96e086461
-- title:
--   Perfect equilibria are a strict refinement of Nash equilibria
-- statement:
--   There is a two-player normal-form game, in which each player has two pure strategies, with a Nash equilibrium (Definition 2.2) that is not a perfect equilibrium (Definition 2.5).
--
--   Writing $\mathrm{Nash}(G)$ and $\mathrm{Perf}(G)$ for the sets of Nash and perfect equilibria of $G$, every perfect equilibrium is a Nash equilibrium, but
--
--   $$\mathrm{Perf}(G)\subsetneq\mathrm{Nash}(G)\quad\text{for some } G .$$
--
--   This is one strict inclusion of the hierarchy of refinements summarized in Appendix B (Figure 3): perfection is a genuine refinement of Nash equilibrium. It rules out equilibria that rely on weakly dominated strategies.
--
--   **Formalization Note** The witness is the identical-interest game in which both players receive $1$ at the profile $(0,0)$ and $0$ otherwise, with the Nash equilibrium in which both play strategy $1$. The statement is existential over `NFGame (Fin 2) (fun _ => Fin 2)` and the profile `πs`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Appendix B, Figure 3, p. 20 (PDF p. 22), with Definitions 2.2-2.5, pp. 4-5.

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem nash_not_perfectEq :
    ∃ (G : NFGame (Fin 2) (fun _ => Fin 2)) (πs : ∀ _ : Fin 2, Fin 2 → ℝ),
      G.IsNash πs ∧ ¬ G.IsPerfectEq πs := by sorry

end ProperEqExtensive.Sec2
