-- Prove2me | Theorems.hex_df.hex_ee.Thm_WeilConjectures_Etale_exists_finite_separable_res1_eq_zero
-- name    : WeilConjectures.Etale.exists_finite_separable_res1_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:59.112598+00:00
-- url     : https://prove2.me/theorems/dfee667b-7440-50da-b0cd-24bb5d245e2d
-- title:
--   A class in $H^1$ of the generic fibre dies after a finite separable extension
-- statement:
--   For a ring $A$ with maximal ideal $\mathfrak m_A$, $A\{t\}$ (Lean `THens A (maximalIdeal A)`) is the henselization of the pair $(A[t],\mathfrak m_A[t]+(t))$. Let $A$ be a noetherian integrally closed strictly henselian local domain with fraction field $F$, $B_F$ the localization of $A\{t\}$ at the nonzero elements of $A$, $M$ a finite abelian group of order invertible in $A$ and $\xi\in H^1(\operatorname{Spec}B_F,M)$. There is a finite separable extension $F'/F$ such that for every ring $B'$ with maps $\zeta:B_F\to B'$ and $\zeta':F'\to B'$ agreeing on $A$, the restriction of $\xi$ along $\operatorname{Spec}\zeta$ is $0$.
--
--   Here $H^1(X,M)=\operatorname{Ext}^1(\mathbb Z_X,M_X)$ on the small étale site (Lean `H1`), and `res1` is the restriction map along a morphism.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Proposition 2.3 and its proof (2.3.3–2.3.4), pp. 60–62 (PDF pp. 65–67). Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 4.3 (tag 03AJ), p. 4. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_84.Def_WeilConjectures_P1Proper_Torsor0A5G
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
open scoped TensorProduct nonZeroDivisors
open WeilConjectures.PoincareDuality.AcycLocal WeilConjectures.P1Proper.Torsor0A5G

theorem WeilConjectures.Etale.exists_finite_separable_res1_eq_zero
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    (F : Type) [Field F] [Algebra A F] [IsFractionRing A F]
    (BF : Type) [CommRing BF] [Algebra (THens A (maximalIdeal A)) BF]
    [IsLocalization (A⁰.map (tBase A (maximalIdeal A))) BF]
    (M : Ab.{1}) [Finite M] (hM : IsUnit ((Nat.card M : ℕ) : A))
    (ξ : H1 (Spec (.of BF)) M) :
    ∃ (F' : Type) (_ : Field F') (_ : Algebra F F') (_ : Algebra A F')
      (_ : IsScalarTower A F F'), FiniteDimensional F F' ∧ Algebra.IsSeparable F F' ∧
      ∀ (BF' : Type) [CommRing BF'] (ζ : BF →+* BF') (ζ' : F' →+* BF'),
        (∀ a : A, ζ (algebraMap (THens A (maximalIdeal A)) BF (tBase A (maximalIdeal A) a)) =
          ζ' (algebraMap A F' a)) →
        res1 (Spec.map (CommRingCat.ofHom ζ)) M ξ = 0 := by sorry
