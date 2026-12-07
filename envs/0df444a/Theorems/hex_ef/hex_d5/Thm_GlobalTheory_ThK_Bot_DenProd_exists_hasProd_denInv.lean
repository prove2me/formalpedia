-- Prove2me | Theorems.hex_ef.hex_d5.Thm_GlobalTheory_ThK_Bot_DenProd_exists_hasProd_denInv
-- name    : GlobalTheory.ThK.Bot.DenProd.exists_hasProd_denInv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:53:21.535664+00:00
-- url     : https://prove2.me/theorems/efd506c6-5bc1-5e80-9f48-33422a439f9c
-- title:
--   Den Prod: exists has Prod den Inv
-- statement:
--   The Den Prod construction uses the exists has Prod den Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAnalyticNonvanishingDenominator.lean#L53-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAnalyticNonvanishingDenominator.lean#L53-L77

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_89.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAnalyticNonvanishingDenominator
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot GlobalTheory.ThK.Bot.DenProd

theorem GlobalTheory.ThK.Bot.DenProd.exists_hasProd_denInv :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) (T : Finset (Pl F)),
    ∃ D : ℂ → ℂ, AnalyticOnNhd ℂ D {s | 0 < s.re} ∧ ∀ s : ℂ, 0 < s.re → D s ≠ 0 ∧ HasProd (fun v : {v : Pl F // v ∉ T} => denInv E n v.1 s) (D s) := by sorry
