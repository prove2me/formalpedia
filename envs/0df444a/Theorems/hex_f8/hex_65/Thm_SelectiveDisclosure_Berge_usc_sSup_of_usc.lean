-- Prove2me | Theorems.hex_f8.hex_65.Thm_SelectiveDisclosure_Berge_usc_sSup_of_usc
-- name    : SelectiveDisclosure.Berge.usc_sSup_of_usc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:04:17.915389+00:00
-- url     : https://prove2.me/theorems/f865d12f-a871-57ab-98e1-c1afcb6efaa1
-- title:
--   Berge maximum theorem (upper half) for an upper semicontinuous objective
-- statement:
--   This is the upper half of **Berge's maximum theorem**, for an objective that is only upper semicontinuous.
--
--   Let $X$ and $P$ be topological spaces, let $G \subseteq X \times P$ be a closed set, and suppose that the second coordinates of all points of $G$ lie in a compact set $K \subseteq P$. For $x \in X$ write $G_x = \{p \in P : (x,p) \in G\}$ for the fibre of $G$ over $x$. Let $f : X \times P \to \mathbb{R}$ be upper semicontinuous on $G$, and let $S \subseteq X$ be a set of points whose fibres $G_x$ are all nonempty. Then the value function
--
--   $$
--   M(x) \;=\; \sup_{p \in G_x} f(x,p)
--   $$
--
--   is upper semicontinuous on $S$ (relative to $S$).
--
--   In the equilibrium construction for Theorem 3, the sender's value at an interim belief is the best value over a closed family of fixed points of the receiver–sender best-reply map (receiver mixed actions, concealment probabilities, recommendation joints). That family is a closed correspondence of the belief with compact range, and the value of a fixed point is only upper semicontinuous because the receiver's best-reply value is. This lemma makes the resulting value function upper semicontinuous, which is what makes its concavification attained by a finite split.
--
--   **Formalization Note** The supremum is Lean's `sSup` of the image of the fibre; each fibre is compact and nonempty, so the supremum is attained.
-- source:
--   Berge (1963), Topological Spaces, Ch. VI §3, Maximum Theorem (upper semicontinuity part); used in Dai, Fudenberg, Pei (2026), Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914, Appendix G (proof of Theorem 3: existence of equilibrium fixed points and attainment of the concavified value)

import Mathlib

namespace SelectiveDisclosure

namespace Berge

/-- **Berge's maximum theorem (upper half), upper semicontinuous objective.** Let `G ⊆ X × P` be
closed with all second coordinates in a compact set `K`, and let `f` be upper semicontinuous on
`G`. Then `x ↦ sup {f (x, p) | (x, p) ∈ G}` is upper semicontinuous on every set `S` of points with
nonempty fibre. -/
theorem usc_sSup_of_usc {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
    {G : Set (X × P)} (hG : IsClosed G) {K : Set P} (hK : IsCompact K)
    (hGK : ∀ z ∈ G, z.2 ∈ K) {f : X × P → ℝ} (hf : UpperSemicontinuousOn f G) {S : Set X}
    (hne : ∀ x ∈ S, ∃ p, (x, p) ∈ G) :
    UpperSemicontinuousOn (fun x => sSup ((fun p => f (x, p)) '' {p | (x, p) ∈ G})) S := by
  sorry

end Berge

end SelectiveDisclosure
