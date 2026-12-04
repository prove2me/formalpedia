-- Prove2me | Theorems.hex_dd.hex_f7.Thm_GroundTheory_ProfCoh_infDecompRestrict_infLocalDecompHom
-- name    : GroundTheory.ProfCoh.infDecompRestrict_infLocalDecompHom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:40.44266+00:00
-- url     : https://prove2.me/theorems/ddf79333-23c9-535e-8e64-65c6ee39c6ff
-- title:
--   Prof Coh: inf Decomp Restrict inf Local Decomp Hom
-- statement:
--   The Prof Coh construction uses the inf Decomp Restrict inf Local Decomp Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/InfColimit.lean#L108-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/InfColimit.lean#L108-L120

import Mathlib
import Definitions.hex_bb.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfRange
import Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_4e.hex_d1.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfColimit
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
open CategoryTheory IsDedekindDomain NumberField IntermediateField GroundTheory.Global
  GroundTheory.Global.SemiLocal FiniteSubfield
open scoped Pointwise NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : NumberField.InfinitePlace K.1}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure v.Completion)
variable {F E : FiniteSubfield} [Fact (K ≤ F)] [Fact (K ≤ E)] [Fact (F ≤ E)]
  [F.1.fixingSubgroup.Normal] [E.1.fixingSubgroup.Normal]

theorem GroundTheory.ProfCoh.infDecompRestrict_infLocalDecompHom
    (σ : Gal(AlgebraicClosure v.Completion/v.Completion)) :
    infDecompRestrict (w := infPlaceOfEmbedding ι F) (w' := infPlaceOfEmbedding ι E)
      (infLocalDecompHom ι E σ) = infLocalDecompHom ι F σ := by sorry
