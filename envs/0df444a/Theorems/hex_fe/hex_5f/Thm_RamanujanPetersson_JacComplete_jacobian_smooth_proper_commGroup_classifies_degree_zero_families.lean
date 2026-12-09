-- Prove2me | Theorems.hex_fe.hex_5f.Thm_RamanujanPetersson_JacComplete_jacobian_smooth_proper_commGroup_classifies_degree_zero_families
-- name    : RamanujanPetersson.JacComplete.jacobian_smooth_proper_commGroup_classifies_degree_zero_families
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T14:44:53.450485+00:00
-- url     : https://prove2.me/theorems/fe5fd5b0-cb65-5dcd-ac16-9244bcf74f76
-- title:
--   Weil's Jacobian of a curve over an algebraically closed field is a smooth proper commutative group scheme with $J(K) \cong \mathrm{Pic}^0$ that classifies degree-zero families
-- statement:
--   Let $K$ be an algebraically closed field and let $F/K$ be a function field in one variable, given as a finite separable extension of the rational function field $K(x)$. Let $X$ be the smooth projective curve over $K$ with function field $F$; its closed points are the places of $F/K$. Let $J$ be Weil's Jacobian of $F/K$: the group scheme over $K$ obtained by the group chunk theorem (theorem 204dcb51) from Weil's birational group law on a dense open of the $g$-th symmetric power of $X$, $g$ the genus (theorem 82fea7a4), together with its canonical identification $\iota \colon J(K) \cong \mathrm{Pic}^0(X)$ of the group of $K$-points with the group of divisor classes of degree $0$.
--
--   **Theorem.**
--
--   1. $J \to \operatorname{Spec} K$ is smooth, separated and proper, and $J$ is a commutative group scheme over $K$.
--   2. (Rational maps to $J$ are morphisms.) Let $V$ be a smooth $K$-scheme with $V$ and $V \times_K V$ integral. Every rational map $f \colon V \dashrightarrow J$ over $K$, defined on a dense open subset of $V$, extends to a unique morphism $\varphi \colon V \to J$ over $K$.
--   3. (Classifying morphisms of degree-zero families.) Let $V$ be as in 2, let $U \subseteq V$ be a dense open subset, let $n \ge 0$, and let $p = (p_1, \dots, p_n)$ and $q = (q_1, \dots, q_n) \colon U \to X^n$ be morphisms over $K$. For a $K$-point $u$ of $U$ put $D_u = \sum_i [p_i(u)] - \sum_i [q_i(u)]$, a divisor of degree $0$ on $X$. Then there is a unique morphism $\varphi \colon V \to J$ over $K$ with $\iota(\varphi(u)) = [D_u]$ in $\mathrm{Pic}^0(X)$ for every $K$-point $u$ of $U$.
--
--   Part 1 is Weil's theorem that his Jacobian is a complete commutative group variety whose $K$-points are the degree-zero divisor classes, and part 3 is the split case of the universal property of the Jacobian: a family of degree-zero divisor classes on $X$ parametrized by $V$ comes from a unique morphism $V \to J$. For $g = 0$ the group $\mathrm{Pic}^0(X)$, hence $J(K)$, is trivial.
--
--   **Formalization Note**: the hypotheses are Mathlib's `FunctionField K F` with `Algebra.IsSeparable (RatFunc K) F` and the scalar towers $K \subseteq K[X] \subseteq K(X) \subseteq F$; `DecidableEq (RatFunc K)` is a technical instance. All other names are from the public Definitions RPLib_F2 (the import `Definitions.Def_RPLib_F2_058` and the files it imports), in the namespace `RamanujanPetersson.JacComplete`. `Jac K F : Over (Spec K)` is Weil's Jacobian, with the library's group-object instance (`GrpObj`) from the group chunk theorem; `IsCommMonObj` (Mathlib) says that the group law is commutative, and `Smooth`, `IsSeparated`, `IsProper` are Mathlib's properties of the structure morphism `(Jac K F).hom`. A $K$-point of an object `Y` of `Over (Spec K)` is a morphism `𝟙_ (Over (Spec K)) ⟶ Y`. `jacPicEquiv K F : (𝟙_ _ ⟶ Jac K F) ≃* Multiplicative (Pic0K K F)` is the isomorphism $\iota$ (a $K$-point goes through the group chunk to a birational translation and then to a divisor class); `PicK K F` is the group of divisors on the places of $F/K$ (`Places.Divisor K F`, finitely supported $\mathbb Z$-valued functions on places) modulo principal divisors, `clsK K F` the class map, and `Pic0K K F` the subgroup of classes of degree $0$. Part 2: a rational map is Mathlib's `V.left.PartialMap (Jac K F).left` (a morphism on a dense open `f.domain`) that lies over $K$ (`f.hom ≫ (Jac K F).hom = f.domain.ι ≫ V.hom`), and $\varphi$ extends it when `f.domain.ι ≫ φ.left = f.hom`. Part 3: `X1O K F` is $X = \mathrm{Sym}^1 X$ as an object over $\operatorname{Spec} K$ (glued from affine charts), `PP K F n` is its $n$-fold fibre power $X^n$ (`PP K F 0 = 𝟙_`, `PP K F (n+1) = PP K F n ⊗ X1O K F`), `prj K F n i : PP K F n ⟶ X1O K F` are the projections, `UO V U` is the open `U` as an object over $\operatorname{Spec} K$ and `ιU V U : UO V U ⟶ V` its inclusion. `kPl x` is the place of $F$ (closed point of $X$) given by a $K$-point `x` of `X1O K F`: it is chosen (`Classical.choose`) among the places $Q$ such that for every base place $P_0$ the Abel-Jacobi morphism `ajO P0 : X1O K F ⟶ Jac K F` sends `x` to the point $\iota^{-1}([Q] - [P_0])$; the library proves such a $Q$ exists (the center of `x`), and it is unique when $g \ge 1$, while for $g = 0$ every degree-zero class is $0$. The divisor $D_u$ is written out as `∑ i, Finsupp.single (kPl (u ≫ p ≫ prj K F n i)) 1 - ∑ i, Finsupp.single (kPl (u ≫ q ≫ prj K F n i)) 1`. The types `K` and `F` live in `Type`.
-- source:
--   A. Weil, Variétés abéliennes et courbes algébriques, Hermann, Paris 1948; J. S. Milne, Jacobian varieties, in: Arithmetic Geometry (G. Cornell, J. H. Silverman, eds.), Springer 1986 (construction of the Jacobian and its universal property)

import Mathlib
import Definitions.hex_a0.hex_d3.Def_RPLib_F2_058

set_option autoImplicit false

open Polynomial CategoryTheory Limits AlgebraicGeometry MonoidalCategory RamanujanPetersson

theorem RamanujanPetersson.JacComplete.jacobian_smooth_proper_commGroup_classifies_degree_zero_families
    (K : Type) [Field K] [IsAlgClosed K] [DecidableEq (RatFunc K)]
    (F : Type) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
    [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
    [Algebra.IsSeparable (RatFunc K) F] :
    Smooth (JacComplete.Jac K F).hom ∧ IsSeparated (JacComplete.Jac K F).hom ∧
      IsProper (JacComplete.Jac K F).hom ∧ IsCommMonObj (JacComplete.Jac K F) ∧
      (∀ (V : Over (Spec (.of K))) [Smooth V.hom] [IsIntegral V.left] [IsIntegral (V ⊗ V).left]
        (f : V.left.PartialMap (JacComplete.Jac K F).left),
        f.hom ≫ (JacComplete.Jac K F).hom = f.domain.ι ≫ V.hom →
          ∃! φ : V ⟶ JacComplete.Jac K F, f.domain.ι ≫ φ.left = f.hom) ∧
      ∀ (V : Over (Spec (.of K))) [Smooth V.hom] [IsIntegral V.left] [IsIntegral (V ⊗ V).left]
        (U : V.left.Opens), Dense (U : Set V.left) →
        ∀ (n : ℕ) (p q : JacComplete.UO V U ⟶ JacComplete.PP K F n),
          ∃! φ : V ⟶ JacComplete.Jac K F, ∀ u : 𝟙_ (Over (Spec (.of K))) ⟶ JacComplete.UO V U,
            ((Multiplicative.toAdd (JacComplete.jacPicEquiv K F (u ≫ JacComplete.ιU V U ≫ φ)) :
                JacComplete.Pic0K K F) : JacComplete.PicK K F) =
              JacComplete.clsK K F
                (∑ i, Finsupp.single (JacComplete.kPl (u ≫ p ≫ JacComplete.prj K F n i)) 1 -
                  ∑ i, Finsupp.single (JacComplete.kPl (u ≫ q ≫ JacComplete.prj K F n i)) 1) := by
  sorry
