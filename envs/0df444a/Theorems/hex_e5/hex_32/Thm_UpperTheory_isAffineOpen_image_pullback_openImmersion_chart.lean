-- Prove2me | Theorems.hex_e5.hex_32.Thm_UpperTheory_isAffineOpen_image_pullback_openImmersion_chart
-- name    : UpperTheory.isAffineOpen_image_pullback_openImmersion_chart
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:31:35.608574+00:00
-- url     : https://prove2.me/theorems/e532bf6c-b86a-50e1-a04f-7acc5587ed48
-- title:
--   Upper Theory: is Affine Open image pullback open Immersion chart
-- statement:
--   The Upper Theory construction uses the is Affine Open image pullback open Immersion chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/IsAffineOpenImagePullbackOpenImmersionChart.lean#L60-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/IsAffineOpenImagePullbackOpenImmersionChart.lean#L60-L103

import Mathlib
import Definitions.hex_25.hex_02.Def_Development_AutomorphicArithmetic_WhittakerHecke_IsAffineOpenImagePullbackOpenImmersionChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TensorProduct

theorem UpperTheory.isAffineOpen_image_pullback_openImmersion_chart :
    ∀ {S C : Type} [CommRing S] [CommRing C] {X W E : Scheme.{0}} (π : W ⟶ X) (N : X.Opens)
        (hN : IsAffineOpen N) (φ : S →+* Γ(X, N)) (τ : E ⟶ Spec (CommRingCat.of S))
        (q : (π ⁻¹ᵁ N).toScheme ⟶ E)
        (_ : IsPullback q (π ∣_ N) τ (hN.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ)))
        (χ : S →+* C) (c : Spec (CommRingCat.of C) ⟶ E) [IsOpenImmersion c]
        (_ : c ≫ τ = Spec.map (CommRingCat.ofHom χ)),
        IsAffineOpen ((π ⁻¹ᵁ N).ι ''ᵁ (q ⁻¹ᵁ c.opensRange)) ∧
        ∃ (hle : (π ⁻¹ᵁ N).ι ''ᵁ (q ⁻¹ᵁ c.opensRange) ≤ π ⁻¹ᵁ N)
          (ρ : C →+* Γ(W, (π ⁻¹ᵁ N).ι ''ᵁ (q ⁻¹ᵁ c.opensRange))),
          IsPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom χ) (Scheme.Hom.appLE π N _ hle) (CommRingCat.ofHom ρ) ∧
          ∀ (O : E.Opens) (f : C), c ⁻¹ᵁ O = PrimeSpectrum.basicOpen f →
            (π ⁻¹ᵁ N).ι ''ᵁ (q ⁻¹ᵁ c.opensRange) ⊓ (π ⁻¹ᵁ N).ι ''ᵁ (q ⁻¹ᵁ O) = W.basicOpen (ρ f) := by sorry
