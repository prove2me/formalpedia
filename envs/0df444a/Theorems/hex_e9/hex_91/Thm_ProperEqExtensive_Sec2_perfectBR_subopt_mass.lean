-- Prove2me | Theorems.hex_e9.hex_91.Thm_ProperEqExtensive_Sec2_perfectBR_subopt_mass
-- name    : ProperEqExtensive.Sec2.perfectBR_subopt_mass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:43:19.672753+00:00
-- url     : https://prove2.me/theorems/e991f91c-5c28-5368-8e03-b7136578b30e
-- title:
--   $\varepsilon$-perfect best responses put mass $\le\varepsilon|S_i|$ on suboptimal strategies
-- statement:
--   Let $G$ be a finite normal-form game, $i$ a player with pure strategies $S_i$, $\varepsilon\ge0$, and $\pi$ a profile in which $\pi_i$ is an $\varepsilon$-perfect best response (Definition 2.3): $\pi_i$ is fully mixed and $\pi_i(a)\le\varepsilon$ whenever some $b$ has $u_i(a,\pi_{-i})<u_i(b,\pi_{-i})$. Call $a\in S_i$ *suboptimal* against $\pi_{-i}$ if such a $b$ exists. Then
--
--   $$\sum_{a\in S_i\ \text{suboptimal}}\pi_i(a)\ \le\ \varepsilon\,|S_i| .$$
--
--   So an $\varepsilon$-perfect best response puts all but $O(\varepsilon)$ of its probability on pure best responses; this is the trembling-hand counterpart of the same estimate for $\varepsilon$-proper best responses (Definition 2.4), and the reason perfect equilibria are Nash equilibria.
--
--   **Formalization Note** $u_i(a,\pi_{-i})$ is `NFGame.devUtil i a π`, and the hypothesis is `NFGame.IsEpsPerfectBR ε i π`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definitions 2.3 and 2.5, p. 5 (PDF p. 7).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem perfectBR_subopt_mass {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (ε : ℝ) (hε : 0 ≤ ε) (i : ι) (π : ∀ j, S j → ℝ)
    (hπ : G.IsEpsPerfectBR ε i π) :
    ∑ a ∈ Finset.univ.filter (fun a => ∃ b, G.devUtil i a π < G.devUtil i b π), π i a ≤
      ε * Fintype.card (S i) := by sorry

end ProperEqExtensive.Sec2
