-- Prove2me | Theorems.hex_fa.hex_33.Thm_GlobalTheory_T_differentiableOn_fourier_coeff_family
-- name    : GlobalTheory.T.differentiableOn_fourier_coeff_family
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:26:01.370783+00:00
-- url     : https://prove2.me/theorems/fa33bfa4-4c30-47f0-9d39-c8221e1bae44
-- title:
--   T: differentiable On fourier coeff family
-- statement:
--   The T construction uses the differentiable On fourier coeff family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOnFourierCoeffFamilyStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOnFourierCoeffFamilyStatement.lean#L9-L10

import Mathlib
import Definitions.hex_ee.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFourierCoeffFamily
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_15.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFourierCoeffFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TauPeriod Complex
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.differentiableOn_fourier_coeff_family : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ} {U : Set E} (a : Pt E g → ℂ), IsOpen U → DifferentiableOn ℂ a (cov U g) → ∀ n : Fin g → ℤ, DifferentiableOn ℂ (fun b => cf (fun z => a (b, z)) n) U := by sorry
