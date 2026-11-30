-- Prove2me | Theorems.hex_fa.hex_f6.Thm_GlobalTheory_AnPer_Charts_perCl_injective
-- name    : GlobalTheory.AnPer.Charts.perCl_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:57:27.569753+00:00
-- url     : https://prove2.me/theorems/faf6c3c8-6d09-525a-a37b-fb018f287bc2
-- title:
--   Charts: per Cl injective
-- statement:
--   The Charts construction uses the per Cl injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodClassInjectiveOfRichCharts.lean#L17-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodClassInjectiveOfRichCharts.lean#L17-L43

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_47.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHolomorphicParamOfDegZeroCompatibleStatement
import Definitions.hex_98.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterFunctionEqZeroOfComposableStatement
import Definitions.hex_88.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodClassInjectiveOfRichCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts TopologicalSpace
open GlobalTheory GlobalTheory.AnPer GlobalTheory.AnPer.Charts
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ}

theorem GlobalTheory.AnPer.Charts.perCl_injective (K : Charts F) (hK : K.Rich) (per per' : Λ →+ Hol F.V)
    (h : K.perCl per = K.perCl per') : per = per' := by sorry
