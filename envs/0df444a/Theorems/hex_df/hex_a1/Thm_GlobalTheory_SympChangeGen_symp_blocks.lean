-- Prove2me | Theorems.hex_df.hex_a1.Thm_GlobalTheory_SympChangeGen_symp_blocks
-- name    : GlobalTheory.SympChangeGen.symp_blocks
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:44:28.252794+00:00
-- url     : https://prove2.me/theorems/dfa19ebc-802d-5679-9d3a-32e7945219f9
-- title:
--   Symp Change Gen: symp blocks
-- statement:
--   The Symp Change Gen construction uses the symp blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticGroupGeneratedByElementary.lean#L118-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticGroupGeneratedByElementary.lean#L118-L124

import Mathlib
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymp
import Definitions.hex_ee.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGroupGeneratedByElementary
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.SympChangeGen
open Matrix GlobalTheory.SympChange
variable {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.SympChangeGen.symp_blocks {a b c d : Matrix κ κ K} (h : IsSymp (fromBlocks a b c d)) :
    aᵀ * c = cᵀ * a ∧ aᵀ * d = 1 + cᵀ * b ∧ bᵀ * d = dᵀ * b := by sorry
