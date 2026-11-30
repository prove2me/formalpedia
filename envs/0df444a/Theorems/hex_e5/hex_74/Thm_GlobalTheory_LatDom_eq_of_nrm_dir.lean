-- Prove2me | Theorems.hex_e5.hex_74.Thm_GlobalTheory_LatDom_eq_of_nrm_dir
-- name    : GlobalTheory.LatDom.eq_of_nrm_dir
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:24:58.391127+00:00
-- url     : https://prove2.me/theorems/e57491e2-d85d-5a9a-82f8-8970dc0ac4d5
-- title:
--   Lat Dom: eq of nrm dir
-- statement:
--   The Lat Dom construction uses the eq of nrm dir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L320-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L320-L328

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.LatDom
variable {E : Type} [Field E] [NumberField E] {j : ℕ}

theorem GlobalTheory.LatDom.eq_of_nrm_dir {x y : MatInf E j} (h : nrm x = nrm y) (h' : dir x = dir y) : x = y := by sorry
