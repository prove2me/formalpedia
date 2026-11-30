-- Prove2me | Theorems.hex_df.hex_f3.Thm_GlobalTheory_EtC_coefSeq_exact
-- name    : GlobalTheory.EtC.coefSeq_exact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:03:30.704213+00:00
-- url     : https://prove2.me/theorems/dff347d0-0259-5c05-b755-5036eb8ab279
-- title:
--   Et C: coef Seq exact
-- statement:
--   The Et C construction uses the coef Seq exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyCoefficientLongExactSequence.lean#L46-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyCoefficientLongExactSequence.lean#L46-L83

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_13.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHypercohomologyIsoOfInjectiveResolution
import Definitions.hex_4a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyMappingConeSecondVariableExact
import Definitions.hex_36.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleCompHomComplexAssocOnCohomologyClasses
import Definitions.hex_64.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactMappingConeResolutionHomotopyEquivStatement
import Definitions.hex_1c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyCoefficientLongExactSequence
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex

theorem GlobalTheory.EtC.coefSeq_exact : _root_.GlobalTheory.EtC.A7 := by sorry
