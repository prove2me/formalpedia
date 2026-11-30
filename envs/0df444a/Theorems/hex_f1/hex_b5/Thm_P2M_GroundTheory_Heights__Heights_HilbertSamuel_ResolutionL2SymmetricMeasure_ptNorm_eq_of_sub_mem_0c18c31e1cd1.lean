-- Prove2me | Theorems.hex_f1.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_ptNorm_eq_of_sub_mem_0c18c31e1cd1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_ptNorm_eq_of_sub_mem_0c18c31e1cd1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:24:49.449471+00:00
-- url     : https://prove2.me/theorems/f1b55056-0b4d-57f8-857a-10761f43653d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution L2 Symmetric Measure pt Norm eq of sub mem 0c18c31e1cd1: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution L2 Symmetric Measur
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution L2 Symmetric Measure pt Norm eq of sub mem 0c18c31e1cd1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution L2 Symmetric Measure pt Norm eq of sub mem 0c18c31e1cd1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/MemCoordIdealOfIsHomogeneous.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/MemCoordIdealOfIsHomogeneous.lean#L55-L61

import Mathlib
import Definitions.hex_06.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MeasurableResPtHsmProjLine
import Definitions.hex_ad.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MemCoordIdealOfIsHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ComplexConjugate ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionL2SymmetricMeasure
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_ptNorm_eq_of_sub_mem_0c18c31e1cd1 {P : Ideal (MvPolynomial J ℤ)} {f g : MvPolynomial J ℤ} (hfg : f - g ∈ P)
    (m : ConeMetric ℂ J) (n : ℕ) {z : J → ℂ} (hz : ∀ h ∈ P, eval z (map (Int.castRingHom ℂ) h) = 0) :
    ptNorm m (Int.castRingHom ℂ) n f z = ptNorm m (Int.castRingHom ℂ) n g z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionL2SymmetricMeasure».«ptNorm_eq_of_sub_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_ptNorm_eq_of_sub_mem_0c18c31e1cd1
