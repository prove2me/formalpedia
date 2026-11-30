-- Prove2me | Theorems.hex_fe.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_SliceBandEnergy_chartDens_energy_9946afa6fa29
-- name    : P2M_GroundTheory_Heights__Heights_SliceBandEnergy_chartDens_energy_9946afa6fa29
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:49:19.860141+00:00
-- url     : https://prove2.me/theorems/fef5cb09-fbde-5326-958e-4cc93cf311b0
-- title:
--   P2 M Ground Theory Heights  Heights Slice Band Energy chart Dens energy 9946afa6fa29: P2 M Ground Theory Heights  Heights Slice Band Energy chart Dens energy 9946afa6fa29
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Band Energy chart Dens energy 9946afa6fa29 construction uses the P2 M Ground Theory Heights  Heights Slice Band Energy chart Dens energy 9946afa6fa29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBandEnergy.lean#L77-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBandEnergy.lean#L77-L109

import Mathlib
import Definitions.hex_86.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBandEnergy
import Definitions.hex_5d.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBandAbsEnergy
import Definitions.hex_c8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLogNormEnergyDensNonneg
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_d9.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMaDensLeibniz
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_70.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntPos
import Definitions.hex_e4.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBandEnergy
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

theorem P2M_GroundTheory_Heights__Heights_SliceBandEnergy_chartDens_energy_9946afa6fa29 {e : ℕ} (h : HermNorm n) {J : Ideal (MvPolynomial (Fin n) ℂ)} {ℓ : Fin n → ℂ}
    {A : Matrix (Fin (e + 1)) (Fin n) ℂ} (f : (Fin n → ℂ) → ℝ) {y : Fin (e + 1) → ℂ}
    (hfin : (fibre (J ⊔ Ideal.span {linForm ℓ - 1}) A y).Finite) :
    chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) A f
        (vecCons (fun x => Real.log (h.dualNorm x) ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) y -
      chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) A (fun x => f x * Real.log (h.dualNorm x))
        (fun _ x => Real.log (h.dualNorm x)) y =
      ∑ x ∈ hfin.toFinset, if hs : ∃ s, IsSheetAt (J ⊔ Ideal.span {linForm ℓ - 1}) A x s then
        f x * gradDens (fun _ : Fin e => (fun x => Real.log (h.dualNorm x)) ∘ hs.choose)
          ((fun x => Real.log (h.dualNorm x)) ∘ hs.choose) ((fun x => Real.log (h.dualNorm x)) ∘ hs.choose) y
        else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceBandEnergy».«chartDens_energy» := P2M_GroundTheory_Heights__Heights_SliceBandEnergy_chartDens_energy_9946afa6fa29
