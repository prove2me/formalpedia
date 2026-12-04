-- Prove2me | Theorems.hex_f0.hex_f3.Thm_GlobalTheory_LowTypeDetermined_inv_eq_of_mem
-- name    : GlobalTheory.LowTypeDetermined.inv_eq_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:28:31.928516+00:00
-- url     : https://prove2.me/theorems/f0f3f468-71ca-5158-8875-adc09b4544d1
-- title:
--   Low Type Determined: inv eq of mem
-- statement:
--   The Low Type Determined construction uses the inv eq of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicitySpaceEqZeroOfLowestKTypes.lean#L154-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicitySpaceEqZeroOfLowestKTypes.lean#L154-L158

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_97.hex_25.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SobolevContinuityLowGeneration
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology InnerProductSpace
open GlobalTheory GlobalTheory.LowTypeDetermined
open Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GardingVec GlobalTheory.LowTypeRestriction
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Matrix (Fin n) (Fin n) ℂ} {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.LowTypeDetermined.inv_eq_of_mem (hG : IsUnit G) {h : Matrix (Fin n) (Fin n) ℂ} (hh : h ∈ Formalism.QuantumDeterminants.UH G) :
    h⁻¹ = G⁻¹ * hᴴ * G := by sorry
