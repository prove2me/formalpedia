-- Prove2me | Theorems.hex_e2.hex_69.Thm_GlobalTheory_T_siegel_theta_slice_integrable
-- name    : GlobalTheory.T.siegel_theta_slice_integrable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:49:18.882427+00:00
-- url     : https://prove2.me/theorems/e2695f5f-1278-5dbe-a08d-71851e888454
-- title:
--   T: siegel theta slice integrable
-- statement:
--   The T construction uses the siegel theta slice integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelThetaSliceIntegrableStatement.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelThetaSliceIntegrableStatement.lean#L12-L17

import Mathlib
import Definitions.hex_d4.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelThetaSliceIntegrable
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_c4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelThetaSliceIntegrableStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siegel_theta_slice_integrable : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (m : Type) [Fintype m]
    [DecidableEq m] (B : (m → F) →ₗ[F] (κ → F)), Function.Injective B →
    ∀ μ : @Measure (m → AF F) (borel _), GlobalTheory.SiegelAvg.IsHaarB μ →
    ∀ φ ∈ schA F κ, (letI : MeasurableSpace (m → AF F) := borel _;
      Integrable (fun t : m → AF F => φ (fun i => ∑ j, t j * algebraMap F (AF F) (B (Pi.single j 1) i))) μ) := by sorry
