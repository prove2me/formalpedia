-- Prove2me | Theorems.hex_e0.hex_59.Thm_GlobalTheory_TorusDilate_memLp_of_mem_schA
-- name    : GlobalTheory.TorusDilate.memLp_of_mem_schA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:15:57.81816+00:00
-- url     : https://prove2.me/theorems/e05920f8-424a-5ad4-a990-febe2f2516c3
-- title:
--   Torus Dilate: mem Lp of mem sch A
-- statement:
--   The Torus Dilate construction uses the mem Lp of mem sch A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusActionModelCoordinates.lean#L46-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusActionModelCoordinates.lean#L46-L56

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIInfScaleMul
import Definitions.hex_b6.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterInvariantAdelicFormEqMulEvalZeroStatement
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_f7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergWordL2Bound
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodinger
import Definitions.hex_de.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralInfiniteScalingStatement
import Definitions.hex_c0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusActionModelCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TorusDilate
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.TorusDilate.memLp_of_mem_schA {κ : Type} [Fintype κ] (μ : @Measure (κ → AF F) (borel _))
    (hμ : @Measure.IsAddHaarMeasure _ _ _ (borel _) μ) {Φ : (κ → AF F) → ℂ} (hΦ : Φ ∈ schA F κ) :
    (letI : MeasurableSpace (κ → AF F) := borel _; MemLp Φ 2 μ) := by sorry
