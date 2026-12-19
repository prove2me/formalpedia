-- Prove2me | Theorems.hex_f8.hex_4c.Thm_GlobalTheory_ThK_LemF_coneLawB
-- name    : GlobalTheory.ThK.LemF.coneLawB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T13:32:20.951638+00:00
-- url     : https://prove2.me/theorems/f84c083e-4d5a-5bfc-ac64-8771904b90e3
-- title:
--   Lem F: cone Law B
-- statement:
--   The Lem F construction uses the cone Law B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeLawSecondOfHyp.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeLawSecondOfHyp.lean#L44-L48

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_51.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartStabilizerStatement
import Definitions.hex_21.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartIntegralStatement
import Definitions.hex_8b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartIdentityStatement
import Definitions.hex_65.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLawSecondOfHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF

theorem GlobalTheory.ThK.LemF.coneLawB : GlobalTheory.FunPr.Hypotheses₂ → ConeLawB := by sorry
