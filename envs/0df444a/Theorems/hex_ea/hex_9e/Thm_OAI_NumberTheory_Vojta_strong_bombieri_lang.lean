-- Prove2me | Theorems.hex_ea.hex_9e.Thm_OAI_NumberTheory_Vojta_strong_bombieri_lang
-- name    : OAI.NumberTheory.Vojta.strong_bombieri_lang
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T22:14:05.631725+00:00
-- url     : https://prove2.me/theorems/ea9eace0-2c9e-5ab4-850a-e671ed5f6335
-- title:
--   Theorem C — strong Bombieri–Lang and finiteness of integral points
-- statement:
--   OpenAI, p. 4: “**Theorem C** (Strong Bombieri–Lang and integral points). *Let $K$ be a finitely generated field of characteristic zero. Let $X/K$ be geometrically integral and projective, of log general type relative to a proper closed subset $D$. Put $U = X \setminus E(X,D)$. For every finitely generated field extension $K'/K$ the following hold. (i) If $D = \emptyset$, then $U(K')$ is finite. (ii) Let $A \subset K'$ be a finitely generated $\mathbb Z$-algebra with fraction field $K'$. Let $\mathcal U$ be a separated $A$-scheme of finite type with a fixed identification $\mathcal U_{K'} \simeq (X \setminus D)_{K'}$. Then $\{x \in \mathcal U(A) : x_{K'} \in U(K')\}$ is finite.*”
--
--   The statement says: for every field $K$ of characteristic zero that is finitely generated over $\mathbb Q$, every scheme $X$ over $K$ that is projective and geometrically integral, every closed proper subset $D$ of $X$ such that $(X, D)$ is a pair of log general type (`Pair`), and every field extension $K'$ of $K$ that is finitely generated over $K$, with $U$ the complement of `E π D`: (i) if $D$ is empty, the set of $K'$-points of $X$ over $K$ whose image lies in $U$ is finite; (ii) for every finitely generated $\mathbb Z$-algebra $A$ with an algebra structure on $K'$ making $K'$ its fraction field, every scheme $\mathcal M$ with a separated, quasi-compact morphism of locally finite type $m : \mathcal M \to \mathrm{Spec}\,A$, and every isomorphism $e$ between the generic fibre of $m$ and the base change to $K'$ of $X \setminus D$ that commutes with the projections to $\mathrm{Spec}\,K'$, the set of sections $s$ of $m$ whose generic fibre, viewed in $X$, has image in $U$ is finite.
--
--   The part (ii) of the statement is for all $A$, $\mathcal M$, $e$ at once, and the identification $e$ is an isomorphism of $K'$-schemes. The paper's $\mathcal U(A)$ is the set of sections of $m$.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri–Lang, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf, p. 4, Theorem C; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/TruncatedVojta.lean (result family 383), Apache License 2.0

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Definitions.hex_61.hex_1f.Def_VojtaTruncated

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter NumberField
open scoped Classical nonZeroDivisors TensorProduct

namespace OAI.NumberTheory.Vojta

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num

theorem strong_bombieri_lang :
  ∀ {K : Type} [Field K] [CharZero K] (_ : (⊤ : IntermediateField ℚ K).FG)
    {X : Scheme.{0}} (π : X ⟶ sp K) [GeometricallyIntegral π] (_ : Projective π)
    (D : Set X) (hD : IsClosed D) (_ : D ≠ Set.univ) (_ : Pair π D)
    {K' : Type} [Field K'] [Algebra K K'] (_ : (⊤ : IntermediateField K K').FG),
    let good := (E π D)ᶜ
    let incl := spMap (algebraMap K K')
    (D = ∅ → Set.Finite {x : sp K' ⟶ X | x ≫ π = incl ∧ Set.range x ⊆ good}) ∧
    ∀ {A : Type} [CommRing A] [Algebra.FiniteType ℤ A] [Algebra A K'] [IsFractionRing A K']
      {M : Scheme.{0}} (m : M ⟶ sp A) [IsSeparated m] [LocallyOfFiniteType m] [QuasiCompact m],
      let generic := spMap (algebraMap A K')
      let W : X.Opens := ⟨Dᶜ, hD.isOpen_compl⟩
      ∀ (e : pullback m generic ≅ pullback (W.ι ≫ π) incl),
        e.hom ≫ pullback.snd _ _ = pullback.snd _ _ →
        Set.Finite {s : sectionsOf m |
          Set.range (sectionBC s generic ≫ e.hom ≫ pullback.fst _ _ ≫ W.ι) ⊆ good} := by
  sorry

end OAI.NumberTheory.Vojta
