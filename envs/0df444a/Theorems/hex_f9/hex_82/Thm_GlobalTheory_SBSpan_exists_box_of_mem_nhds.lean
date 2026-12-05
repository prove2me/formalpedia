-- Prove2me | Theorems.hex_f9.hex_82.Thm_GlobalTheory_SBSpan_exists_box_of_mem_nhds
-- name    : GlobalTheory.SBSpan.exists_box_of_mem_nhds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:43:51.005878+00:00
-- url     : https://prove2.me/theorems/f9821a0b-9980-5471-b864-f60491222a1f
-- title:
--   SBSpan: exists box of mem nhds
-- statement:
--   The SBSpan construction uses the exists box of mem nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu.lean#L23-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu.lean#L23-L69

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.SBSpan
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.SBSpan.exists_box_of_mem_nhds {N : Set (Af F)} (hN : N ∈ 𝓝 0) :
    ∃ B : ∀ v : Pl F, AddSubgroup (Fv F v), IsBox B ∧ ∀ α : Af F, (∀ v, evalV F v α ∈ B v) → α ∈ N := by sorry
