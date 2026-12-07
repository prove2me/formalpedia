-- Prove2me | Theorems.hex_f9.hex_a4.Thm_HMS_mirror_partner_exists_unique
-- name    : HMS.mirror_partner_exists_unique
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T22:57:37.358364+00:00
-- url     : https://prove2.me/theorems/f9a449f9-d391-5fed-a804-80e80f2c70af
-- title:
--   The mirror partner of a Calabi–Yau diamond exists and is unique on the diamond
-- statement:
--   **Goal.** Every Calabi–Yau Hodge diamond has a mirror partner, and the partner is unique within the diamond.
--
--   Concretely: let $n$ be the manifold dimension and let $h : \mathbb{N} \to \mathbb{N} \to \mathbb{N}$ be a Hodge diamond that is $\pi$-rotation invariant, $h^{p,q} = h^{n-p,\,n-q}$ for all $p, q \le n$ — the article's "for any Calabi–Yau manifold the Hodge diamond is unchanged by a rotation by $\pi$ radians". Then there exists a family $h^Y : \mathbb{N} \to \mathbb{N} \to \mathbb{N}$ such that:
--
--   1. $h^Y$ is again $\pi$-rotation invariant: $h^{Y,p,q} = h^{Y,n-p,\,n-q}$ for all $p, q \le n$;
--   2. the pair is related by the mirror exchange — the $\pi/2$ rotation of the article, "the Hodge diamonds of mirror Calabi–Yau manifolds are related by a rotation by $\pi/2$ radians": $h^{p,q} = h^{Y,n-p,\,q}$ for all $p, q \le n$;
--   3. $h^Y$ is **unique within the diamond**: any $\pi$-rotation-invariant $h^Z$ related to $h$ by the same exchange agrees with $h^Y$ at every $(p,q)$ with $p, q \le n$ — the only range where the mirror exchange constrains Hodge numbers.
--
--   This packages exactly the data of the framework's `MirrorPair` structure (both diamonds Calabi–Yau, related by the exchange $h^{p,q} = h^{Y,n-p,q}$) as an existence-and-uniqueness claim about the correspondence itself: the mirror correspondence pairs every Calabi–Yau diamond with exactly one partner — there are no orphan Calabi–Yau diamonds. Uniqueness is asserted only within the diamond because outside $p, q \le n$ the exchange imposes no condition.
-- source:
--   Wikipedia, Homological mirror symmetry, https://en.wikipedia.org/wiki/Homological_mirror_symmetry — quoted statements (reproduced verbatim in the definition file's header): "for any Calabi–Yau manifold the Hodge diamond is unchanged by a rotation by π radians"; "the Hodge diamonds of mirror Calabi–Yau manifolds are related by a rotation by π/2 radians"; "Mirror symmetry translates the dimension number of the (p, q)-th differential form hp,q for the original manifold into hn-p,q of that for the counter pair manifold". Replaces the goal reference HMS.mirror_pair_symmetric (published node a5b161fc), flagged in moderator review as content-free index arithmetic on free functions.

import Mathlib
import Definitions.hex_43.hex_2e.Def_HMS

namespace HMS

/-- **GOAL (open problem).**  The mirror partner of a Calabi–Yau diamond exists and is
unique on the diamond: for every π-rotation-invariant Hodge diamond $h$ of
$n$-dimensional Calabi–Yau manifolds there is a counter-pair diamond $h^Y$ such that

* $h^Y$ is again a Calabi–Yau diamond (π-rotation invariant),
* the pair is related by the mirror exchange, the π/2 rotation: $h^{p,q} = h^{Y,n-p,q}$
  for all $p, q \le n$ (exactly the `hmirror` data of `HMS.MirrorPair`), and
* the partner is **unique within the diamond**: any other π-rotation-invariant diamond
  $h^Z$ related to $h$ by the same exchange agrees with $h^Y$ at every $(p,q)$ with
  $p, q \le n$ — the only range where the mirror exchange constrains Hodge numbers.

This is the pairing statement of the cited article, made as a genuine existence and
uniqueness claim rather than a rearrangement of the data of an assumed pair: "the Hodge
diamonds of mirror Calabi–Yau manifolds are related by a rotation by π/2 radians" and
"for any Calabi–Yau manifold the Hodge diamond is unchanged by a rotation by π radians"
together say that the mirror correspondence pairs every Calabi–Yau diamond with exactly
one mirror partner — there are no orphan Calabi–Yau diamonds.  The existence part takes
the π/2-rotated diamond `HMS.mirrorDiamond n h` as the witness and uses the proved
`HMS.mirror_exchange_preserves_calabi_yau` for its π-rotation invariance; the uniqueness
part collapses $n - (n - p) = p$ (the proved `HMS.nat_le_sub_sub`).  It replaces the
former goal `HMS.mirror_pair_symmetric`, which the moderator correctly flagged as
content-free index arithmetic on free functions. -/
theorem mirror_partner_exists_unique (n : ℕ) (h : ℕ → ℕ → ℕ)
    (hcy : IsCalabiYauDiamond n h) :
    ∃ hY : ℕ → ℕ → ℕ,
      IsCalabiYauDiamond n hY ∧
      (∀ p q, p ≤ n → q ≤ n → h p q = hY (n - p) q) ∧
      ∀ hZ : ℕ → ℕ → ℕ, IsCalabiYauDiamond n hZ →
        (∀ p q, p ≤ n → q ≤ n → h p q = hZ (n - p) q) →
        ∀ p q, p ≤ n → q ≤ n → hY p q = hZ p q := by
  sorry

end HMS
