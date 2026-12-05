-- Prove2me | Theorems.hex_e1.hex_82.Thm_WeilConjectures_Etale_exists_section_of_henselian_origin_isTrivial
-- name    : WeilConjectures.Etale.exists_section_of_henselian_origin_isTrivial
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:55.452319+00:00
-- url     : https://prove2.me/theorems/e182d475-5f11-5b45-90c7-eaeb3badb129
-- title:
--   A finite étale cover of $V'$ trivial at level zero has a section
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$; for an open $V\subseteq\operatorname{Spec}R$, $V'$ (Lean `originalOpen R V`) is its preimage in $\operatorname{Spec}R\langle t\rangle$, and the level-zero subscheme of $V'$ (Lean `originalLevel R V 0`) is $V'\cap\{t=0\}$. Let $A$ be a noetherian integrally closed strictly henselian local domain, $V\subseteq\operatorname{Spec}A$ open with complement of codimension $\ge2$, and $\pi:W\to V'$ finite étale with $W$ nonempty, whose base change to the level-zero subscheme is isomorphic to the split cover with $r$ sheets. Then $\pi$ has a section.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.4 and its proof, pp. 61–62 (PDF pp. 66–67). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale TensorProduct
open WeilConjectures.Etale.FormalCoverTrivializations WeilConjectures.Etale.PuncturedSectionAlgebra

theorem WeilConjectures.Etale.exists_section_of_henselian_origin_isTrivial
    (A : Type) [CommRing A] [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V)
    {Vprime : Scheme.{0}} [Nonempty Vprime] (π : Vprime ⟶ (originalOpen A V).toScheme)
    [IsFinite π] [Etale π] (r : ℕ)
    (h0 : Nonempty ((smallEtaleBaseChange (pullback.fst (originalOpen A V).ι
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (Polynomial.henselianPowerIdeal A (0 + 1))))))).obj
        (MorphismProperty.Over.mk ⊤ π inferInstance) ≅ splitObject (originalLevel A V 0) r)) :
    ∃ s : (originalOpen A V).toScheme ⟶ Vprime, s ≫ π = 𝟙 _ := by sorry
