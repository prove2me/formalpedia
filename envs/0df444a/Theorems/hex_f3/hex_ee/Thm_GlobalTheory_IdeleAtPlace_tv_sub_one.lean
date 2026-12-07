-- Prove2me | Theorems.hex_f3.hex_ee.Thm_GlobalTheory_IdeleAtPlace_tv_sub_one
-- name    : GlobalTheory.IdeleAtPlace.tv_sub_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:39:31.046172+00:00
-- url     : https://prove2.me/theorems/f3eefc57-8905-57ec-a244-c329c43d3f37
-- title:
--   Idele At Place: tv sub one
-- statement:
--   The Idele At Place construction uses the tv sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdeleCharacterValue.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdeleCharacterValue.lean#L59-L61

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_14.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleCharacterValue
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IdeleAtPlace
open Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.IdeleAtPlace.tv_sub_one (w₀ : InfinitePlace F) (ξ : E) : tv w₀ ξ - 1 = idem w₀ ⊗ₜ[F] (ξ - 1) := by sorry
