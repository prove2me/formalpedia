-- Prove2me | Theorems.hex_f9.hex_80.Thm_GroundTheory_ProfCoh_orbitShapiroIso_hom
-- name    : GroundTheory.ProfCoh.orbitShapiroIso_hom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:51:03.186901+00:00
-- url     : https://prove2.me/theorems/f980a54b-1627-5443-b42a-3fc0afaa7f11
-- title:
--   Prof Coh: orbit Shapiro Iso hom
-- statement:
--   The Prof Coh construction uses the orbit Shapiro Iso hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/IsDiscreteRepCoindStabRep.lean#L208-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/IsDiscreteRepCoindStabRep.lean#L208-L212

import Mathlib
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_26.hex_99.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Product
import Definitions.hex_2c.hex_60.Def_GroundTheory_GlobalFields_HerbrandQuotients_CycTateNegOneOrbitEquivSymmMk
import Definitions.hex_12.hex_b2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_IsDiscreteRepCoindStabRep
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
open CategoryTheory Limits GroundTheory.Global
universe u
variable {k G X : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MulAction G X] [MulAction.IsPretransitive G X]
  {M : X → Type u} [∀ x, AddCommGroup (M x)] [∀ x, Module k (M x)]
  {ρ : Representation k G (∀ x, M x)} (hρ : PermutesFactors ρ) {x₀ : X} (U : OpenSubgroup G)
  (hU : ∀ g, g ∈ (U : Subgroup G) ↔ g • x₀ = x₀)
  [IsDiscreteRep (Rep.of ρ)] [IsDiscreteRep (Rep.of (stabRep ρ hρ x₀ (U : Subgroup G) hU))]

theorem GroundTheory.ProfCoh.orbitShapiroIso_hom (n : ℕ) :
    (orbitShapiroIso hρ U hU n).hom =
      cohomologyMapAlong (U : Subgroup G).subtype (continuous_subgroup_subtype _)
        (orbitProj hρ hU) n := by sorry

attribute [defeq] GroundTheory.ProfCoh.orbitShapiroIso_hom
