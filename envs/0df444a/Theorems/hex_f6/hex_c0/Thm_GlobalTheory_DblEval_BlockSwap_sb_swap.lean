-- Prove2me | Theorems.hex_f6.hex_c0.Thm_GlobalTheory_DblEval_BlockSwap_sb_swap
-- name    : GlobalTheory.DblEval.BlockSwap.sb_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:29:21.941163+00:00
-- url     : https://prove2.me/theorems/f6c0ccc2-2e24-5482-b365-8cb6f5142022
-- title:
--   Block Swap: sb swap
-- statement:
--   The Block Swap construction uses the sb swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartREqPartLSwap.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartREqPartLSwap.lean#L50-L52

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_ee.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartREqPartLSwap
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DblEval
noncomputable section
open GlobalTheory GlobalTheory.DblEval GlobalTheory.DblEval.BlockSwap
open scoped Classical
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.DblEval.BlockSwap.sb_swap {X : Type} [TopologicalSpace X] {κ κ' : Type} {g : (κ ⊕ κ' → X) → ℂ} (hg : g ∈ SB (κ ⊕ κ' → X)) :
    (fun z : κ' ⊕ κ → X => g (swapV z)) ∈ SB (κ' ⊕ κ → X) := by sorry
