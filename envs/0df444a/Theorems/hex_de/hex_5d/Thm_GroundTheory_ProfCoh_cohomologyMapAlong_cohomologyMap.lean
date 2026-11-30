-- Prove2me | Theorems.hex_de.hex_5d.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_cohomologyMap
-- name    : GroundTheory.ProfCoh.cohomologyMapAlong_cohomologyMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:34:28.990508+00:00
-- url     : https://prove2.me/theorems/de5d8368-881d-5eba-b441-28c4fada8c96
-- title:
--   Prof Coh: cohomology Map Along cohomology Map
-- statement:
--   The Prof Coh construction uses the cohomology Map Along cohomology Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Projection.lean#L109-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Projection.lean#L109-L120

import Mathlib
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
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
open CategoryTheory MonoidalCategory TensorProduct
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →* G)
  (hφ : Continuous φ) {p : ℕ}

theorem GroundTheory.ProfCoh.cohomologyMapAlong_cohomologyMap {A A' : Rep.{u} k G} {B : Rep.{u} k H} [IsDiscreteRep A]
    [IsDiscreteRep A'] [IsDiscreteRep B] (f : A ⟶ A') (g : Rep.res φ A' ⟶ B)
    (w : cohomology A p) :
    cohomologyMapAlong φ hφ g p (cohomologyMap f p w) =
      cohomologyMapAlong φ hφ ((Rep.resFunctor φ).map f ≫ g) p w := by sorry
