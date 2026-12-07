-- Prove2me | Theorems.hex_fe.hex_f1.Thm_GlobalTheory_ThK_Bot_zpow_max_mem_iff
-- name    : GlobalTheory.ThK.Bot.zpow_max_mem_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:47:32.159484+00:00
-- url     : https://prove2.me/theorems/fef1a137-c35c-5b49-bb86-842be28bffa1
-- title:
--   Bot: zpow max mem iff
-- statement:
--   The Bot construction uses the zpow max mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionLatticeSupport.lean#L48-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionLatticeSupport.lean#L48-L59

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_07.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionLatticeSupport
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
open Formalism.UG (IsUnifV qV)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n d : ℕ}

theorem GlobalTheory.ThK.Bot.zpow_max_mem_iff {ϖ : Fv F v} (hϖ : ϖ ∈ v.adicCompletionIntegers F) (hϖ0 : ϖ ≠ 0) (e : ℤ) (z : Fv F v) :
    ϖ ^ (-max e 0) * z ∈ v.adicCompletionIntegers F ↔
      ϖ ^ (-e) * z ∈ v.adicCompletionIntegers F ∧ z ∈ v.adicCompletionIntegers F := by sorry
