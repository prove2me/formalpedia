-- Prove2me | Theorems.hex_ee.hex_00.Thm_GroundTheory_Global_index_range_ideleClassNorm_dvd_card_abelianization
-- name    : GroundTheory.Global.index_range_ideleClassNorm_dvd_card_abelianization
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:20:17.792913+00:00
-- url     : https://prove2.me/theorems/ee001ba0-3181-51e2-8424-7b12b292d12c
-- title:
--   Global: index range idele Class Norm dvd card abelianization
-- statement:
--   The Global construction uses the index range idele Class Norm dvd card abelianization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/NormLimitation.lean#L81-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/NormLimitation.lean#L81-L129

import Mathlib
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Definitions.hex_ef.hex_fd.Def_GroundTheory_GlobalFields_ExistenceTheorem_NormLimitation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup AdeleBaseChange
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section

theorem GroundTheory.Global.index_range_ideleClassNorm_dvd_card_abelianization {K M : Type*} [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M] :
    (ideleClassNorm K M).range.index ∣ Nat.card (Abelianization Gal(M/K)) := by sorry
