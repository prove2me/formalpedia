-- Prove2me | Theorems.hex_f4.hex_ca.Thm_GroundTheory_ProfCoh_unitsInfl_two_injective
-- name    : GroundTheory.ProfCoh.unitsInfl_two_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:57:45.723872+00:00
-- url     : https://prove2.me/theorems/f4ca6ee2-67c4-52cc-946a-d23358f52c0b
-- title:
--   Prof Coh: units Infl two injective
-- statement:
--   The Prof Coh construction uses the units Infl two injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/OrderInfRes.lean#L194-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/OrderInfRes.lean#L194-L198

import Mathlib
import Definitions.hex_c5.hex_29.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderBound
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_43.hex_4d.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderInfRes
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
open CategoryTheory CategoryTheory.Limits
universe u
variable (K F M : Type u) [Field K] [Field F] [Field M] [Algebra K F] [Algebra K M] [Algebra F M]
  [IsScalarTower K F M]
variable [Normal K F]
variable [FiniteDimensional K M] [IsGalois K M]

theorem GroundTheory.ProfCoh.unitsInfl_two_injective : Function.Injective (unitsInfl K F M 2).hom := by sorry
