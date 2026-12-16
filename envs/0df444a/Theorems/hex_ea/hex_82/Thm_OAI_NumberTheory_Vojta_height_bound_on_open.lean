-- Prove2me | Theorems.hex_ea.hex_82.Thm_OAI_NumberTheory_Vojta_height_bound_on_open
-- name    : OAI.NumberTheory.Vojta.height_bound_on_open
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T22:13:47.043309+00:00
-- url     : https://prove2.me/theorems/ea82e200-cc04-5228-9858-a1c75e909c6d
-- title:
--   Theorem B — a height bound on the geometric open
-- statement:
--   OpenAI, p. 4: “**Theorem B** (Height on the geometric open). *Let $(X,D)$ be a projective pair of log general type over a number field $K$, with $X$ geometrically integral of positive dimension, $D$ a proper closed subset and $H$ ample. Put $U = X \setminus E(X,D)$ and let $\tau$ be as in (1.2). For every $S$ as above, integer $r \ge 1$ and $0 < c < \tau$, one has $c\, h_H(x) \le d(F) + N_S^{(1)}(D,x) + O_{r,c}(1)$ (1.3) for every $x \in U(\overline K)$ with $F = K(x)$ and $[F:K] \le r$.*”
--
--   The statement says: for every number field $K$ and every scheme $X$ over $K$ with a projective, geometrically integral structure morphism and positive Krull dimension, every closed proper subset $D$ of $X$ such that $(X, D)$ is a pair of log general type (`Pair`), every ample line bundle $H$, every counting model $M$, every integer $r \ge 1$ and every real $c$ with $0 < c < \tau$ (`slopeThreshold π D H`), and every Weil height $h_H$ of $H$, there is a real $C$ such that for every algebraic point $x$ whose closed point is outside the exceptional locus `E π D` and every field of definition $F$ of degree at most $r$ over $K$, $c\,h_H(x) \le d(F) + \mathrm{count}_M(D, x) + C$.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri–Lang, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf, p. 4, Theorem B; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/TruncatedVojta.lean (result family 383), Apache License 2.0

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Definitions.hex_61.hex_1f.Def_VojtaTruncated

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter NumberField
open scoped Classical nonZeroDivisors TensorProduct

namespace OAI.NumberTheory.Vojta

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num

attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial in
theorem height_bound_on_open :
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K)
    (_ : Projective π) [GeometricallyIntegral π] (_ : 0 < topologicalKrullDim X)
    (D : Set X) (_ : IsClosed D) (_ : D ≠ Set.univ) (_ : Pair π D)
    (H : X.Modules) (_ : IsLine H) (_ : Ample H)
    (M : CountingModel π) (r : ℕ) (_ : 1 ≤ r)
    (c : ℝ) (_ : 0 < c) (_ : c < slopeThreshold π D H)
    (h_H : AlgPt π → ℝ) (_ : Weil H h_H),
    ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
      supp x.val ∉ E π D → Module.finrank K P.F ≤ r →
      c * h_H x ≤ normalizedLogDiscriminant P.F + count M D P.desc + C := by
  sorry

end OAI.NumberTheory.Vojta
