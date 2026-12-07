-- Prove2me | Theorems.hex_f9.hex_ae.Thm_GlobalTheory_SchrCyclic_mem_of_sep
-- name    : GlobalTheory.SchrCyclic.mem_of_sep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:55:50.925481+00:00
-- url     : https://prove2.me/theorems/f9ae8c9a-0bbf-5537-b403-81fa7f0402cc
-- title:
--   Schr Cyclic: mem of sep
-- statement:
--   The Schr Cyclic construction uses the mem of sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSpanTranslatesOfNonzeroSchwartz.lean#L23-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSpanTranslatesOfNonzeroSchwartz.lean#L23-L88

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_81.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSpanTranslatesOfNonzeroSchwartz
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SchrCyclic
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.SchrCyclic.mem_of_sep {V Y : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (e : Y → V → ℂ) (he : ∀ y a b, e y (a + b) = e y a * e y b)
    (S : Submodule ℂ (V → ℂ)) (hS : ∀ y, ∀ h ∈ S, (fun x => e y x * h x) ∈ S)
    (U : AddSubgroup V) (hU : IsOpen (U : Set V))
    (hsep : ∀ x ∉ U, ∃ y, (∀ u ∈ U, e y u = 1) ∧ e y x ≠ 1)
    {f : V → ℂ} (hf : f ∈ S) (hfc : HasCompactSupport f) :
    (fun x => if x ∈ U then f x else 0) ∈ S := by sorry
