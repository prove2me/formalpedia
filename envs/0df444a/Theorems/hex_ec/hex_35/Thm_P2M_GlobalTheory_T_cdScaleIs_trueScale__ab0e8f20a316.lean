-- Prove2me | Theorems.hex_ec.hex_35.Thm_P2M_GlobalTheory_T_cdScaleIs_trueScale__ab0e8f20a316
-- name    : P2M_GlobalTheory_T_cdScaleIs_trueScale__ab0e8f20a316
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:14:22.665632+00:00
-- url     : https://prove2.me/theorems/ec358f53-18f9-5e93-bf62-fbc2020cf007
-- title:
--   P2 M Global Theory T cd Scale Is true Scale  ab0e8f20a316: P2 M Global Theory T cd Scale Is true Scale  ab0e8f20a316
-- statement:
--   The P2 M Global Theory T cd Scale Is true Scale  ab0e8f20a316 construction uses the P2 M Global Theory T cd Scale Is true Scale  ab0e8f20a316 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrueScaleIsScaleStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrueScaleIsScaleStatement.lean#L7-L8

import Mathlib
import Definitions.hex_07.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueScaleIsScale
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_06.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueScaleIsScaleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_cdScaleIs_trueScale__ab0e8f20a316 : ∀ cd : CDHaar, CdScaleIs cd (trueScale cd) := by sorry

alias «GlobalTheory».«T».«cdScaleIs_trueScale'» := P2M_GlobalTheory_T_cdScaleIs_trueScale__ab0e8f20a316
