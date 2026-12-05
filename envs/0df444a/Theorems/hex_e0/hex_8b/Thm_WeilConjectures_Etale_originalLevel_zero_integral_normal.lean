-- Prove2me | Theorems.hex_e0.hex_8b.Thm_WeilConjectures_Etale_originalLevel_zero_integral_normal
-- name    : WeilConjectures.Etale.originalLevel_zero_integral_normal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:00:04.236024+00:00
-- url     : https://prove2.me/theorems/e08b5f42-f173-5e6d-8d8a-9a664829cdb5
-- title:
--   The level-zero subscheme of $V'$ is integral and normal
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$; for an open $V\subseteq\operatorname{Spec}R$, $V'$ (Lean `originalOpen R V`) is its preimage in $\operatorname{Spec}R\langle t\rangle$, and the level-zero subscheme of $V'$ (Lean `originalLevel R V 0`) is $V'\cap\{t=0\}$. Let $R$ be a henselian local integrally closed domain and $V\subseteq\operatorname{Spec}R$ an open containing the generic point. The level-zero subscheme of $V'$ is integral with integrally closed local rings, and the ring map from $R\langle t\rangle/(t)$ to its function field is injective.
-- source:
--   Stacks Project, chapter Properties of Schemes (chapter PDF compiled 2026-07-14), Lemma 3.3 (tag 01OM) and Section 7 (tag 033H), p. 3–9. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_31.hex_17.Def_Polynomial_HenselianPolynomialTruncation
import Definitions.hex_dc.hex_9b.Def_Polynomial_PolynomialPowerQuotients
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Polynomial
open WeilConjectures.Etale.FormalCoverTrivializations

theorem WeilConjectures.Etale.originalLevel_zero_integral_normal (R : Type) [CommRing R] [HenselianLocalRing R]
    [IsDomain R] [IsIntegrallyClosed R] (V : TopologicalSpace.Opens (PrimeSpectrum R))
    (hV : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ V) :
    ∃ (_ : IsIntegral (originalLevel R V 0)),
      (∀ x : originalLevel R V 0, IsDomain ((originalLevel R V 0).presheaf.stalk x) ∧
        IsIntegrallyClosed ((originalLevel R V 0).presheaf.stalk x)) ∧
      Function.Injective (Spec.preimage ((originalLevel R V 0).fromSpecStalk
        (genericPoint (originalLevel R V 0)) ≫ pullback.snd (originalOpen R V).ι
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (henselianPowerIdeal R (0 + 1))))))).hom := by sorry
