-- Prove2me | Theorems.hex_db.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_SliceBandEnergy_abs_chartDens_le_d6cf30150281
-- name    : P2M_GroundTheory_Heights__Heights_SliceBandEnergy_abs_chartDens_le_d6cf30150281
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:35:28.339558+00:00
-- url     : https://prove2.me/theorems/dbe95a34-4170-5e6d-96e5-6d83d6eab01b
-- title:
--   P2 M Ground Theory Heights  Heights Slice Band Energy abs chart Dens le d6cf30150281: P2 M Ground Theory Heights  Heights Slice Band Energy abs chart Dens le d6cf30150281
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Band Energy abs chart Dens le d6cf30150281 construction uses the P2 M Ground Theory Heights  Heights Slice Band Energy abs chart Dens le d6cf30150281 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBandEnergy.lean#L24-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBandEnergy.lean#L24-L38

import Mathlib
import Definitions.hex_86.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBandEnergy
import Definitions.hex_5d.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBandAbsEnergy
import Definitions.hex_c8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLogNormEnergyDensNonneg
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_d9.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMaDensLeibniz
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_70.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntPos
import Definitions.hex_e4.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBandEnergy
import Theorems.hex_28.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_abs_chartDens_le_2f3f1c71cee6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceBandEnergy
variable {n : ℕ}
open Classical

theorem P2M_GroundTheory_Heights__Heights_SliceBandEnergy_abs_chartDens_le_d6cf30150281 {d : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    (hfin : ∀ y, (fibre J A y).Finite) (f f₁ f₂ : (Fin n → ℂ) → ℝ) (φ : Fin d → (Fin n → ℂ) → ℝ) {K : ℝ}
    (hf : ∀ x ∈ zeroSet J, |f x| ≤ K * |f₁ x| + K * |f₂ x|) (y : Fin d → ℂ) :
    |chartDens J A f φ y| ≤ K * chartAbsDens J A f₁ φ y + K * chartAbsDens J A f₂ φ y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceBandEnergy».«abs_chartDens_le» := P2M_GroundTheory_Heights__Heights_SliceBandEnergy_abs_chartDens_le_d6cf30150281
