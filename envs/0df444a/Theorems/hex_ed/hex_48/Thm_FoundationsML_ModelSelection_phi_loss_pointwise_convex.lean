-- Prove2me | Theorems.hex_ed.hex_48.Thm_FoundationsML_ModelSelection_phi_loss_pointwise_convex
-- name    : FoundationsML.ModelSelection.phi_loss_pointwise_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:43:11.475992+00:00
-- url     : https://prove2.me/theorems/ed48e0e5-ebd0-47bf-ad10-ce31b26baaab
-- title:
--   $u\mapsto L_\Phi(x,u)=\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u)$ is convex
-- statement:
--   The pointwise $\Phi$-loss is convex in the score (Section 4.7, p. 75).
--
--   Let $\Phi:\mathbb R\to\mathbb R$ be convex and let $x$ be a point with $\eta(x)\in[0,1]$. Then the map
--   $$u\longmapsto L_\Phi(x,u)=\eta(x)\,\Phi(-u)+(1-\eta(x))\,\Phi(u)$$
--   is convex on $\mathbb R$.
--
--   The book notes: "Since $\Phi$ is convex, $u\mapsto L_\Phi(x,u)$ is convex as a sum of two convex functions." This convexity makes the definition of the $\Phi$-Bayes solution $h^*_\Phi(x)=\operatorname{argmin}_uL_\Phi(x,u)$ a convex optimization problem, whose optimality condition is the subgradient balance (4.11) used in Proposition 4.6.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, p. 75 ('Since Phi is convex, u -> L_Phi(x,u) is convex as a sum of two convex functions')

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

namespace FoundationsML.ModelSelection

/-- Convexity of the pointwise Φ-loss (Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, Section 4.7, p. 75): for convex `Φ` and `η(x) ∈ [0,1]`,
`u ↦ L_Φ(x,u) = η(x) Φ(−u) + (1 − η(x)) Φ(u)` is convex "as a sum of two convex functions". -/
theorem phi_loss_pointwise_convex {X : Type*} (η : X → ℝ) (Φ : ℝ → ℝ) (hΦconv : ConvexOn ℝ Set.univ Φ)
    (x : X) (hη : η x ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (fun u => PhiLossPointwise η Φ x u) := by sorry

end FoundationsML.ModelSelection
