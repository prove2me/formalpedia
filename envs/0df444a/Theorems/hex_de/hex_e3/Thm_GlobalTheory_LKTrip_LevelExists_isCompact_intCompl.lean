-- Prove2me | Theorems.hex_de.hex_e3.Thm_GlobalTheory_LKTrip_LevelExists_isCompact_intCompl
-- name    : GlobalTheory.LKTrip.LevelExists.isCompact_intCompl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:09:26.211804+00:00
-- url     : https://prove2.me/theorems/dee38ef2-e145-46af-bc86-da9913271eec
-- title:
--   Level Exists: is Compact int Compl
-- statement:
--   The Level Exists construction uses the is Compact int Compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/T2SpaceTensorRatFiniteAlgebraModuleTopology.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/T2SpaceTensorRatFiniteAlgebraModuleTopology.lean#L14-L26

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
open GlobalTheory.LKTrip.LevelExists

theorem GlobalTheory.LKTrip.LevelExists.isCompact_intCompl (v : HeightOneSpectrum ℤ) :
    IsCompact (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) := by sorry
