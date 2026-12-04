-- Prove2me | Theorems.hex_ee.hex_49.Thm_GroundTheory_ProfCoh_cochainOf_cocyclesOneOfHom
-- name    : GroundTheory.ProfCoh.cochainOf_cocyclesOneOfHom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:07:45.639608+00:00
-- url     : https://prove2.me/theorems/ee499883-fb87-5a9e-98ca-daf01e323b89
-- title:
--   Prof Coh: cochain Of cocycles One Of Hom
-- statement:
--   The Prof Coh construction uses the cochain Of cocycles One Of Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/Bockstein.lean#L118-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/Bockstein.lean#L118-L125

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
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
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GroundTheory.ProfCoh.cochainOf_cocyclesOneOfHom (A : Rep.{u} k G) [IsDiscreteRep A]
    (hA : ∀ (g : G) (a : A), A.ρ g a = a) (f : G → A) (hf : IsLocallyConstant f)
    (hmul : ∀ g h : G, f (g * h) = f g + f h) (v : Fin 1 → G) :
    cochainOf A (cocycleι A 1 (cocyclesOneOfHom A hA f hf hmul)) v = f (v 0) := by sorry
