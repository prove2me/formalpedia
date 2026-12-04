-- Prove2me | Theorems.hex_fe.hex_8b.Thm_GroundTheory_ProfCoh_tateCompactCochainsResMap_add
-- name    : GroundTheory.ProfCoh.tateCompactCochainsResMap_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:32.992041+00:00
-- url     : https://prove2.me/theorems/fe8b00c3-e6e5-5ed9-aacb-ed673caea810
-- title:
--   Prof Coh: tate Compact Cochains Res Map add
-- statement:
--   The Prof Coh construction uses the tate Compact Cochains Res Map add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/DevissageDefs.lean#L45-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/DevissageDefs.lean#L45-L64

import Mathlib
import Definitions.hex_76.hex_22.Def_GroundTheory_ProfiniteCohomology_RealPlaces_CupSequence
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Definitions.hex_2f.hex_e3.Def_GroundTheory_ProfiniteCohomology_RealPlaces_DevissageDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
variable {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]

theorem GroundTheory.ProfCoh.tateCompactCochainsResMap_add (g₁ g₂ : A ⟶ B) :
    tateCompactCochainsResMap φ ψ (g₁ + g₂) =
      tateCompactCochainsResMap φ ψ g₁ + tateCompactCochainsResMap φ ψ g₂ := by sorry
