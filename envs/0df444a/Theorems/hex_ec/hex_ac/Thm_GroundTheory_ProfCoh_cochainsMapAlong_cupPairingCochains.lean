-- Prove2me | Theorems.hex_ec.hex_ac.Thm_GroundTheory_ProfCoh_cochainsMapAlong_cupPairingCochains
-- name    : GroundTheory.ProfCoh.cochainsMapAlong_cupPairingCochains
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:48:33.618528+00:00
-- url     : https://prove2.me/theorems/ecacc55c-169e-54f1-bf2a-07843952192f
-- title:
--   Prof Coh: cochains Map Along cup Pairing Cochains
-- statement:
--   The Prof Coh construction uses the cochains Map Along cup Pairing Cochains property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseTransport.lean#L176-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseTransport.lean#L176-L191

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Definitions.hex_55.hex_a2.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseTransport
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
noncomputable section
variable {k G G' : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] {ι ι' : Type u} {H : ι → Type u}
  {H' : ι' → Type u} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
  [∀ j, Group (H' j)] [∀ j, TopologicalSpace (H' j)] [∀ j, IsTopologicalGroup (H' j)]
  (φ : ∀ i, H i →ₜ* G) (φ' : ∀ j, H' j →ₜ* G') (θ : G ≃ₜ* G') (e : ι ≃ ι') (ψ : ∀ i, H i ≃ₜ* H' (e i))
  (hcomm : ∀ i h, θ (φ i h) = φ' (e i) (ψ i h))
variable {K₁ K₂ : Type u} [Group K₁] [TopologicalSpace K₁] [IsTopologicalGroup K₁] [Group K₂]
  [TopologicalSpace K₂] [IsTopologicalGroup K₂] (ι₀ : K₁ →* K₂) (hι₀ : Continuous ι₀)
  {A B C : Rep.{u} k K₂} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
  {A₁ B₁ C₁ : Rep.{u} k K₁} [IsDiscreteRep A₁] [IsDiscreteRep B₁] [IsDiscreteRep C₁]
  (a : Rep.res ι₀ A ⟶ A₁) (b : Rep.res ι₀ B ⟶ B₁) (c : Rep.res ι₀ C ⟶ C₁) (μ : A ⊗ B ⟶ C)
  (μ₁ : A₁ ⊗ B₁ ⟶ C₁) (hμ : (Rep.resFunctor ι₀).map μ ≫ c = resTensorHom ι₀ a b ≫ μ₁)
include hμ

theorem GroundTheory.ProfCoh.cochainsMapAlong_cupPairingCochains {r s n : ℕ} (h : r + s = n) (x : (cochainsComplex A).X r)
    (z : (cochainsComplex B).X s) :
    ((cochainsMapAlong ι₀ hι₀ c).f n).hom (cupPairingCochains μ h x z) =
      cupPairingCochains μ₁ h (((cochainsMapAlong ι₀ hι₀ a).f r).hom x)
        (((cochainsMapAlong ι₀ hι₀ b).f s).hom z) := by sorry
