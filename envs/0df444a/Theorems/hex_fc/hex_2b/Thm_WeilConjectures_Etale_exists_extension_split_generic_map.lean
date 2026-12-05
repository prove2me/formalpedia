-- Prove2me | Theorems.hex_fc.hex_2b.Thm_WeilConjectures_Etale_exists_extension_split_generic_map
-- name    : WeilConjectures.Etale.exists_extension_split_generic_map
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:54.485804+00:00
-- url     : https://prove2.me/theorems/fc2b224e-c6a4-5ae2-957b-16447b0b4b7e
-- title:
--   After a finite separable extension, the cover extends and splits at level zero
-- statement:
--   For a ring $A$ with maximal ideal $\mathfrak m_A$, $A\{t\}$ (Lean `THens A (maximalIdeal A)`) is the henselization of the pair $(A[t],\mathfrak m_A[t]+(t))$. Let $A$ be a noetherian integrally closed strictly henselian local domain with fraction field $F$, $B_F$ the localization of $A\{t\}$ at the nonzero elements of $A$, $E$ a domain finite étale over $B_F$ (and an $A\{t\}$-algebra compatibly), $K=\operatorname{Frac}B_F$ and $L=\operatorname{Frac}E$, with $L/K$ finite Galois of degree $m$ invertible in $A$. For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$; for an open $V\subseteq\operatorname{Spec}R$, $V'$ (Lean `originalOpen R V`) is its preimage in $\operatorname{Spec}R\langle t\rangle$, and the level-zero subscheme of $V'$ (Lean `originalLevel R V 0`) is $V'\cap\{t=0\}$. There are a finite separable extension $F_3/F$, a domain $A_3$ with fraction field $F_3$, finite over $A$, noetherian, integrally closed, henselian local with separably closed residue field, an open $V_3\subseteq\operatorname{Spec}A_3$ with complement of codimension $\ge2$, a finite finitely presented $A_3\langle t\rangle$-algebra $C_3$ étale over $A_3\langle t\rangle$ at every prime over $V_3'$, an $A_3\langle t\rangle$-algebra structure on $F_3$ killing $t$, $r\neq0$ with $F_3\otimes_{A_3\langle t\rangle}C_3\cong F_3^r$, and a ring isomorphism $e_3:A\{t\}\otimes_AA_3\cong A_3\langle t\rangle$ which is the identity on $A_3$, such that every ring map $\kappa:C_3\to T$ inverting the nonzero elements of $A$ comes with a ring map $\chi:E\to T$ agreeing with $\kappa\circ e_3$ on $A\{t\}$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, 2.3.3, reductions a)–e) in the proof of Proposition 2.3, pp. 60–61 (PDF pp. 65–66). P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.4 and its proof, pp. 61–62 (PDF pp. 66–67). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing AlgebraicGeometry
open scoped TensorProduct nonZeroDivisors
open WeilConjectures.PoincareDuality.AcycLocal WeilConjectures.Etale.Henselization
open WeilConjectures.Etale.FormalCoverTrivializations

theorem WeilConjectures.Etale.exists_extension_split_generic_map
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    (F : Type) [Field F] [Algebra A F] [IsFractionRing A F]
    (BF : Type) [CommRing BF] [Algebra (THens A (maximalIdeal A)) BF]
    [IsLocalization (A⁰.map (tBase A (maximalIdeal A))) BF]
    (E : Type) [CommRing E] [IsDomain E] [Algebra BF E] [Module.Finite BF E] [Algebra.Etale BF E]
    [Algebra (THens A (maximalIdeal A)) E] [IsScalarTower (THens A (maximalIdeal A)) BF E]
    (K L : Type) [Field K] [Field L] [Algebra BF K] [IsFractionRing BF K] [Algebra E L]
    [IsFractionRing E L] [Algebra K L] [Algebra BF L] [IsScalarTower BF K L] [IsScalarTower BF E L]
    [IsGalois K L] [FiniteDimensional K L] (hm : IsUnit ((Module.finrank K L : ℕ) : A)) :
    letI : Algebra A (THens A (maximalIdeal A)) := (tBase A (maximalIdeal A)).toAlgebra
    ∃ (F₃ : Type) (_ : Field F₃) (_ : Algebra F F₃) (_ : Algebra A F₃)
      (_ : IsScalarTower A F F₃), FiniteDimensional F F₃ ∧ Algebra.IsSeparable F F₃ ∧
    ∃ (A₃ : Type) (_ : CommRing A₃) (_ : IsDomain A₃) (_ : Algebra A A₃) (_ : Algebra A₃ F₃)
      (_ : IsScalarTower A A₃ F₃) (_ : IsFractionRing A₃ F₃),
      Module.Finite A A₃ ∧ IsNoetherianRing A₃ ∧ IsIntegrallyClosed A₃ ∧
    ∃ (_ : HenselianLocalRing A₃), IsSepClosed (ResidueField A₃) ∧
    ∃ V₃ : TopologicalSpace.Opens (PrimeSpectrum A₃), PrimeSpectrum.ComplementCodimAtLeastTwo V₃ ∧
    ∃ (C₃ : Type) (_ : CommRing C₃) (_ : Algebra (henselianOrigin A₃) C₃),
      Module.Finite (henselianOrigin A₃) C₃ ∧ Algebra.FinitePresentation (henselianOrigin A₃) C₃ ∧
      (∀ (Q : Ideal C₃) [hQ : Q.IsPrime],
        (Spec.map (CommRingCat.ofHom (algebraMap (henselianOrigin A₃) C₃))) ⟨Q, hQ⟩ ∈
          originalOpen A₃ V₃ → Algebra.IsEtaleAt (henselianOrigin A₃) Q) ∧
    ∃ (_ : Algebra (henselianOrigin A₃) F₃) (_ : IsScalarTower A₃ (henselianOrigin A₃) F₃),
      henselianPowerIdeal A₃ (0 + 1) ≤ RingHom.ker (algebraMap (henselianOrigin A₃) F₃) ∧
    ∃ r : ℕ, r ≠ 0 ∧ Nonempty ((F₃ ⊗[henselianOrigin A₃] C₃) ≃ₐ[F₃] (Fin r → F₃)) ∧
    ∃ e₃ : THens A (maximalIdeal A) ⊗[A] A₃ ≃+* henselianOrigin A₃,
      (∀ a : A₃, e₃ (1 ⊗ₜ a) = algebraMap A₃ (henselianOrigin A₃) a) ∧
      ∀ (T : Type) [CommRing T] (κ : C₃ →+* T),
        (∀ a : A, a ≠ 0 → IsUnit (κ (algebraMap (henselianOrigin A₃) C₃
          (algebraMap A₃ (henselianOrigin A₃) (algebraMap A A₃ a))))) →
        ∃ χ : E →+* T, ∀ h : THens A (maximalIdeal A),
          χ (algebraMap (THens A (maximalIdeal A)) E h) =
            κ (algebraMap (henselianOrigin A₃) C₃ (e₃ (h ⊗ₜ 1))) := by sorry
