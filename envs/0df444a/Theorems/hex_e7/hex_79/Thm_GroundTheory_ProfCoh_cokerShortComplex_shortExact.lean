-- Prove2me | Theorems.hex_e7.hex_79.Thm_GroundTheory_ProfCoh_cokerShortComplex_shortExact
-- name    : GroundTheory.ProfCoh.cokerShortComplex_shortExact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:07:49.153161+00:00
-- url     : https://prove2.me/theorems/e779ca6c-8da0-560f-90d9-e3388f801a6a
-- title:
--   Prof Coh: coker Short Complex short Exact
-- statement:
--   The Prof Coh construction uses the coker Short Complex short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/Devissage.lean#L47-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/Devissage.lean#L47-L57

import Mathlib
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_a7.hex_8a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_Devissage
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
open CategoryTheory
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] {A B : Rep.{u} k G} (i : A ⟶ B)

theorem GroundTheory.ProfCoh.cokerShortComplex_shortExact (hi : Function.Injective i.hom) :
    (cokerShortComplex i).ShortExact := by sorry
