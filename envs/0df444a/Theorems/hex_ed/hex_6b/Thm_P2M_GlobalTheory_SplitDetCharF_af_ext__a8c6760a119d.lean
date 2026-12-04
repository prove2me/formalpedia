-- Prove2me | Theorems.hex_ed.hex_6b.Thm_P2M_GlobalTheory_SplitDetCharF_af_ext__a8c6760a119d
-- name    : P2M_GlobalTheory_SplitDetCharF_af_ext__a8c6760a119d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:00:14.015149+00:00
-- url     : https://prove2.me/theorems/ed6b5881-c042-58f5-b81a-6d52be3a099b
-- title:
--   P2 M Global Theory Split Det Char F af ext  a8c6760a119d: P2 M Global Theory Split Det Char F af ext  a8c6760a119d
-- statement:
--   The P2 M Global Theory Split Det Char F af ext  a8c6760a119d construction uses the P2 M Global Theory Split Det Char F af ext  a8c6760a119d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHalfAbstract.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHalfAbstract.lean#L50-L51

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_73.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebra
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.SplitDetCharF
variable (F : Type) [Field F] [NumberField F]

theorem P2M_GlobalTheory_SplitDetCharF_af_ext__a8c6760a119d {x y : Af F} (h : ∀ v, evalV F v x = evalV F v y) : x = y := by sorry

alias «GlobalTheory».«SplitDetCharF».«af_ext'» := P2M_GlobalTheory_SplitDetCharF_af_ext__a8c6760a119d
