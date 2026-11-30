-- Prove2me | Theorems.hex_e7.hex_d4.Thm_GlobalTheory_StepBoundOneRep_smooth_of_mem_lowKSub
-- name    : GlobalTheory.StepBoundOneRep.smooth_of_mem_lowKSub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:28:54.987429+00:00
-- url     : https://prove2.me/theorems/e7d4efce-a3b9-4536-a1c5-4b67500503c0
-- title:
--   Step Bound One Rep: smooth of mem low KSub
-- statement:
--   The Step Bound One Rep construction uses the smooth of mem low KSub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothOfMemLowKSub.lean#L62-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothOfMemLowKSub.lean#L62-L86

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_50.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrbitStepSpace
import Definitions.hex_b5.hex_34.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_NoncompactGeneratorRaisesPfil
import Definitions.hex_5f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmoothCompactSupportFixLowestKType
import Definitions.hex_71.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqrtNsqLeOfAbsLe
import Definitions.hex_7c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContDiffExtension
import Definitions.hex_7e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KTypeGeneratedByHighest
import Definitions.hex_47.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumNormSqOfIsometry
import Definitions.hex_8e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVecUnitaryModule
import Definitions.hex_2e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfValTwoEqCvalR
import Definitions.hex_1f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothOfMemLowKSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.StepBoundOneRep
open GlobalTheory.IndefiniteRowSideFullHecke.OrbitDifferenceSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.StepBoundOneRep.smooth_of_mem_lowKSub {n : ℕ} (ε : Fin n → Bool) (lam : Fin n → ℝ) {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (hU : IsURepOn (UJset ε) σ)
    (hS : IsKTypeOf ε σ (lowK ε lam) (lowKSub ε lam σ)) (v : H) (hv : v ∈ lowKSub ε lam σ) :
    SmoothOnGV ε (fun g => σ g v) := by sorry
