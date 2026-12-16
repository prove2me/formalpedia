-- Prove2me | Theorems.hex_f5.hex_21.Thm_GlobalTheory_ConeSoB_dbl_mem
-- name    : GlobalTheory.ConeSoB.dbl_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:26:38.647379+00:00
-- url     : https://prove2.me/theorems/f5214b8b-eadf-5a04-bbe7-c8c409d5b2f8
-- title:
--   Cone So B: dbl mem
-- statement:
--   The Cone So B construction uses the dbl mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerTheta.lean#L12-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerTheta.lean#L12-L85

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_2d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSchwartzSpaceUnitaryStableStatement
import Definitions.hex_5b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEvaluationIntertwinesThetaStatement
import Definitions.hex_00.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEvaluationThetaEquivariantStatement
import Definitions.hex_b4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
noncomputable section
open GlobalTheory GlobalTheory.ConeSoB

theorem GlobalTheory.ConeSoB.dbl_mem {κ Z A B : Type} [MeasurableSpace A] [MeasurableSpace B] (μA : Measure A) (μB : Measure B)
    (V : Submodule ℂ (κ → ℂ)) [FiniteDimensional ℂ V] (g : A → B → κ → ℂ) (hg : ∀ a b, g a b ∈ V)
    (hint : ∀ y, (∀ a, Integrable (fun b => g a b y) μB) ∧ Integrable (fun a => ∫ b, g a b y ∂μB) μA) :
    (fun y => ∫ a, ∫ b, g a b y ∂μB ∂μA) ∈ V ∧
      ∀ (T : (κ → ℂ) →ₗ[ℂ] (Z → ℂ)) (Y : Z), (∀ a b, T (g a b) Y = 0) → T (fun y => ∫ a, ∫ b, g a b y ∂μB ∂μA) Y = 0 := by sorry
