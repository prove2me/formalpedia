-- Prove2me | Theorems.hex_ee.hex_14.Thm_P2M_GlobalTheory_T_exists_smooth_average_eq_of_mem_lowKSub__cd2bf6a39501
-- name    : P2M_GlobalTheory_T_exists_smooth_average_eq_of_mem_lowKSub__cd2bf6a39501
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:14:08.609231+00:00
-- url     : https://prove2.me/theorems/ee14d1fd-0406-550f-807e-6a817e9fa4d4
-- title:
--   P2 M Global Theory T exists smooth average eq of mem low KSub  cd2bf6a39501: P2 M Global Theory T exists smooth average eq of mem low KSub  cd2bf6a39501
-- statement:
--   The P2 M Global Theory T exists smooth average eq of mem low KSub  cd2bf6a39501 construction uses the P2 M Global Theory T exists smooth average eq of mem low KSub  cd2bf6a39501 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSmoothAverageEqOfMemLowKSubStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSmoothAverageEqOfMemLowKSubStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c4.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmoothAverageEqOfMemLowKSub
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_25.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmoothAverageEqOfMemLowKSubStatement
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
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_smooth_average_eq_of_mem_lowKSub__cd2bf6a39501 : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (lam : Fin n → ℝ) (w : H), IsURepOn (UJset ε) σ → IsKTypeOf ε σ (lowK ε lam) (lowKSub ε lam σ) → w ∈ lowKSub ε lam σ → w ≠ 0 → ∀ u ∈ lowKSub ε lam σ, ∃ F : (Fin n → Fin n → ℂ) → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ u = ∫ g : UJ ε, F (fun i j => umat g i j) • σ (umat g) w ∂(muG ε) := by sorry

alias «GlobalTheory».«T».«exists_smooth_average_eq_of_mem_lowKSub'» := P2M_GlobalTheory_T_exists_smooth_average_eq_of_mem_lowKSub__cd2bf6a39501
