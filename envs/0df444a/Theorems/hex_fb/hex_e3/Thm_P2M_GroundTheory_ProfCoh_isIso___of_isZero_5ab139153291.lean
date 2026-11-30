-- Prove2me | Theorems.hex_fb.hex_e3.Thm_P2M_GroundTheory_ProfCoh_isIso___of_isZero_5ab139153291
-- name    : P2M_GroundTheory_ProfCoh_isIso___of_isZero_5ab139153291
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:37:33.08926+00:00
-- url     : https://prove2.me/theorems/fbe37a5e-8bcc-5e39-b8e3-9d78a9e5986f
-- title:
--   P2 M Ground Theory Prof Coh is Iso   of is Zero 5ab139153291: P2 M Ground Theory Prof Coh is Iso   of is Zero 5ab139153291
-- statement:
--   The P2 M Ground Theory Prof Coh is Iso   of is Zero 5ab139153291 construction uses the P2 M Ground Theory Prof Coh is Iso   of is Zero 5ab139153291 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/Higher.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/Higher.lean#L74-L80

import Mathlib
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_7f.hex_41.Def_GroundTheory_ProfiniteCohomology_CoinducedModules_CohomologyCoindCokernelIsoHom
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {X : ShortComplex (Rep.{u} k G)} [IsDiscreteRep X.X₁] [IsDiscreteRep X.X₂]
  [IsDiscreteRep X.X₃]

theorem P2M_GroundTheory_ProfCoh_isIso___of_isZero_5ab139153291 (hX : X.ShortExact) (n : ℕ) (h₁ : IsZero (cohomology X.X₂ (n + 1)))
    (h₂ : IsZero (cohomology X.X₂ (n + 1 + 1))) : IsIso (δ hX (n + 1) (n + 1 + 1) rfl) := by sorry

alias «GroundTheory».«ProfCoh».«isIso_δ_of_isZero» := P2M_GroundTheory_ProfCoh_isIso___of_isZero_5ab139153291
