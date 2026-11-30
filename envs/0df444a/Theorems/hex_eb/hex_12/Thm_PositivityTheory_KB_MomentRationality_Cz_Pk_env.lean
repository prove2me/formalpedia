-- Prove2me | Theorems.hex_eb.hex_12.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_env
-- name    : PositivityTheory.KB.MomentRationality.Cz.Pk.env
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:59:59.577229+00:00
-- url     : https://prove2.me/theorems/eb121382-048a-5469-8b4b-29a238586157
-- title:
--   Pk: env
-- statement:
--   The Pk construction uses the env property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/ConeStep.lean#L40-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/ConeStep.lean#L40-L81

import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
import Definitions.hex_14.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_ConeStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}

theorem PositivityTheory.KB.MomentRationality.Cz.Pk.env (M T : ℝ) : ∃ R1 : ℝ, ∀ (n p k : Matrix (Fin N) (Fin N) ℂ) (s0 s : Fin N → ℝ), Cone T s0 →
    (∀ i, |s i - s0 i| ≤ 1) → n.BlockTriangular id → (∀ i j, i ≤ j → ‖n i j‖ ≤ 2 * Real.exp (s0 i - s0 j)) →
    p.BlockTriangular id → (∀ i j, ‖p i j‖ ≤ M) → k ∈ unitaryGroup (Fin N) ℂ →
    ∀ i j, ‖(diagonal (fun i => ((Real.exp (-s0 i) : ℝ) : ℂ)) *
      (n * p * diagonal (fun i => ((Real.exp (s i) : ℝ) : ℂ)) * k)) i j‖ ≤ R1 := by sorry
