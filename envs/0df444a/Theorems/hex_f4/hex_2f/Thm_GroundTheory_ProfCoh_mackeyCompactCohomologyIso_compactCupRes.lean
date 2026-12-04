-- Prove2me | Theorems.hex_f4.hex_2f.Thm_GroundTheory_ProfCoh_mackeyCompactCohomologyIso_compactCupRes
-- name    : GroundTheory.ProfCoh.mackeyCompactCohomologyIso_compactCupRes
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:19.394596+00:00
-- url     : https://prove2.me/theorems/f42f1da9-ebd8-5db5-b09d-7d52fb565aa0
-- title:
--   Prof Coh: mackey Compact Cohomology Iso compact Cup Res
-- statement:
--   The Prof Coh construction uses the mackey Compact Cohomology Iso compact Cup Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L457-L486
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L457-L486

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_dd.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConjHomotopyFunCupCochainZeroRight
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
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
open CategoryTheory MonoidalCategory TensorProduct GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)]
  [∀ v, TopologicalSpace (Hv v)] [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)]
  (V : OpenSubgroup G) (φ : ∀ v, Hv v →ₜ* G)
variable {N₁ N₂ N₃ : Rep.{u} k (V : Subgroup G)} [IsDiscreteRep N₁] [IsDiscreteRep N₂]
  [IsDiscreteRep N₃] (μ : N₁ ⊗ N₂ ⟶ N₃)

theorem GroundTheory.ProfCoh.mackeyCompactCohomologyIso_compactCupRes {r s n : ℕ} (h : r + s = n)
    (y : compactCohomologyRes φ (Rep.coind (V : Subgroup G).subtype N₁) r)
    (x : cohomology (Rep.coind (V : Subgroup G).subtype N₂) s) :
    (mackeyCompactCohomologyIso V φ N₃ n).hom.hom
        (compactCupRes φ (coindPairing (V : Subgroup G) μ) h y x) =
      compactCupRes (mackeyFamily V φ) μ h ((mackeyCompactCohomologyIso V φ N₁ r).hom.hom y)
        ((shapiroMap V N₂ s).hom x) := by sorry
