-- Prove2me | Theorems.hex_e4.hex_40.Thm_GroundTheory_ProfCoh_homotopy_ofEq_hom_apply
-- name    : GroundTheory.ProfCoh.homotopy_ofEq_hom_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:47.504184+00:00
-- url     : https://prove2.me/theorems/e440a327-f4ee-557a-a4cd-2f5fca21a0bd
-- title:
--   Prof Coh: homotopy of Eq hom apply
-- statement:
--   The Prof Coh construction uses the homotopy of Eq hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseTransport.lean#L161-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseTransport.lean#L161-L163

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Definitions.hex_55.hex_a2.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseTransport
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
omit [IsTopologicalGroup G] [IsTopologicalGroup G']

theorem GroundTheory.ProfCoh.homotopy_ofEq_hom_apply {C D : CochainComplex (ModuleCat.{u} k) ℕ} {f g : C ⟶ D} (h : f = g) (i j : ℕ)
    (x : C.X i) : ((Homotopy.ofEq h).hom i j).hom x = 0 := by sorry
