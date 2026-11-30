-- Prove2me | Theorems.hex_e3.hex_e8.Thm_GlobalTheory_OddThetaNorm_weight_invariant
-- name    : GlobalTheory.OddThetaNorm.weight_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:07:31.5633+00:00
-- url     : https://prove2.me/theorems/e3e87eda-fe5a-5c22-ad9b-7d7319245125
-- title:
--   Odd Theta Norm: weight invariant
-- statement:
--   The Odd Theta Norm construction uses the weight invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OddThetaNormUnimodularLattice.lean#L221-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OddThetaNormUnimodularLattice.lean#L221-L227

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_47.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AreaBoundedOfDiscrEqOne
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_9f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableAtDerivAtZero
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators UpperHalfPlane Real Pointwise
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.OddThetaNorm
variable {Λ : AddSubgroup ℂ} {a : ℂ} {τ : ℍ} (ha : a ≠ 0)
  (h : ∀ x, x ∈ Λ ↔ ∃ m n : ℤ, a * (m * (τ : ℂ) + n) = x)
include ha h
omit ha h

theorem GlobalTheory.OddThetaNorm.weight_invariant {g : ℂ → ℂ}
    (hg : ∀ ω ∈ Λ, ∀ z, U1 Λ ω g z = (if ω / 2 ∈ Λ then 1 else -1) * g z) :
    ∀ ω ∈ Λ, ∀ z, ‖g (z + ω)‖ ^ 2 * Real.exp (-π * ‖z + ω‖ ^ 2 / area Λ) =
      ‖g z‖ ^ 2 * Real.exp (-π * ‖z‖ ^ 2 / area Λ) := by sorry
