-- Prove2me | Theorems.hex_e8.hex_48.Thm_GlobalTheory_sgl_isKInjective
-- name    : GlobalTheory.sgl_isKInjective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T23:06:25.615137+00:00
-- url     : https://prove2.me/theorems/e8488833-b83e-558b-ba92-d88be8814be2
-- title:
--   Global Theory: sgl is KInjective
-- statement:
--   The Global Theory construction uses the sgl is KInjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MappingConeTermsSheafExtSubsingleton.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MappingConeTermsSheafExtSubsingleton.lean#L28-L35

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_45.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyCoefficientLongExactSequenceStatement
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_e6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackPushforwardFunctorialStatement
import Definitions.hex_7b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MappingConeTermsSheafExtSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory

theorem GlobalTheory.sgl_isKInjective {R : Type} [CommRing R] (I : Shv R) [Injective I] : (sgl I).IsKInjective := by sorry
