-- Prove2me | Theorems.hex_f9.hex_06.Thm_GlobalTheory_LocNormDVR_artinian
-- name    : GlobalTheory.LocNormDVR.artinian
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:01:02.254328+00:00
-- url     : https://prove2.me/theorems/f9069549-bab8-4de6-8014-7278c35bb083
-- title:
--   Loc Norm DVR: artinian
-- statement:
--   The Loc Norm DVR construction uses the artinian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationNormalizationRootAdjoinIsDVR.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationNormalizationRootAdjoinIsDVR.lean#L12-L15

import Mathlib
import Definitions.hex_a2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapIntegralClosureTensorEq
import Definitions.hex_8c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisationDvrTensorSeparableFiniteStatement
import Definitions.hex_3e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationIntegralClosureArtinianReducedDomainStatement
import Definitions.hex_a2.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerUniformiserAdjoinRootTensorIsReducedStatement
import Definitions.hex_5f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationNormalizationRootAdjoinIsDVR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.LocNormDVR

theorem GlobalTheory.LocNormDVR.artinian (S L D : Type) [CommRing S] [Field L] [Algebra S L] [CommRing D] [Algebra S D]
    [Module.Finite S D] : IsArtinianRing (TensorProduct S D L) := by sorry
