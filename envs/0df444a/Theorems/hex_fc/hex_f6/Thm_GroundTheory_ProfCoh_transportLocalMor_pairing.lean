-- Prove2me | Theorems.hex_fc.hex_f6.Thm_GroundTheory_ProfCoh_transportLocalMor_pairing
-- name    : GroundTheory.ProfCoh.transportLocalMor_pairing
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:42:33.317688+00:00
-- url     : https://prove2.me/theorems/fcf6e020-e312-5510-816a-9641748f144b
-- title:
--   Prof Coh: transport Local Mor pairing
-- statement:
--   The Prof Coh construction uses the transport Local Mor pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseTransport.lean#L209-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseTransport.lean#L209-L221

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
variable {A' B' C' : Rep.{u} k G'} [IsDiscreteRep A'] [IsDiscreteRep B'] [IsDiscreteRep C']
  {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
  (fA : Rep.res θ.toMulEquiv.toMonoidHom A' ⟶ A) (fB : Rep.res θ.toMulEquiv.toMonoidHom B' ⟶ B)
  (fC : Rep.res θ.toMulEquiv.toMonoidHom C' ⟶ C) (μ' : A' ⊗ B' ⟶ C') (μ : A ⊗ B ⟶ C)
  (hμ : (Rep.resFunctor θ.toMulEquiv.toMonoidHom).map μ' ≫ fC =
    resTensorHom θ.toMulEquiv.toMonoidHom fA fB ≫ μ)
omit [IsTopologicalGroup G] [IsTopologicalGroup G'] [∀ i, IsTopologicalGroup (H i)]
  [∀ j, IsTopologicalGroup (H' j)] [IsDiscreteRep A'] [IsDiscreteRep B'] [IsDiscreteRep C']
  [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
include hμ

theorem GroundTheory.ProfCoh.transportLocalMor_pairing (i : ι) :
    (Rep.resFunctor (ψ i).toMulEquiv.toMonoidHom).map ((Rep.resFunctor (φ' (e i)).toMonoidHom).map μ') ≫
        transportLocalMor φ φ' θ e ψ hcomm fC i =
      resTensorHom (ψ i).toMulEquiv.toMonoidHom (transportLocalMor φ φ' θ e ψ hcomm fA i)
        (transportLocalMor φ φ' θ e ψ hcomm fB i) ≫ (Rep.resFunctor (φ i).toMonoidHom).map μ := by sorry
