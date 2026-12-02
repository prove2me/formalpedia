-- Prove2me | Theorems.hex_e0.hex_00.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_step_07424fff2796
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_step_07424fff2796
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:42:10.246214+00:00
-- url     : https://prove2.me/theorems/e0003907-5a25-5313-a616-a02996683af5
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half Metric Local step 07424fff2796: P2 M Ground Theory Heights  Heights For Second Half Metric Local step 07424fff2796
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half Metric Local step 07424fff2796 construction uses the P2 M Ground Theory Heights  Heights For Second Half Metric Local step 07424fff2796 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/MetricLocal.lean#L46-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/MetricLocal.lean#L46-L91

import Mathlib
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ff.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterExtLocal
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
import Definitions.hex_b2.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_MetricLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
open GroundTheory.Heights₂.Heights.ForSecondHalf.MetricLocal
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_step_07424fff2796 {I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ} (hI : IsRFamily I)
    {P : Ideal (MRing ι)} {m : ℕ} (L L' : Fin m → HermLine ι) (A A' : HermLine ι)
    (hP : IsArithVar P (m + 1)) (hL : ∀ j, IsSmoothHerm (L j)) (hL' : ∀ j, IsSmoothHerm (L' j))
    (hA : IsSmoothHerm A) (hA' : IsSmoothHerm A') (ha : ∀ j, (L j).a = (L' j).a) (haA : A.a = A'.a)
    (hh : ∀ j, ∀ z ∈ mcPts P, (L j).h z = (L' j).h z) (hhA : ∀ z ∈ mcPts P, A.h z = A'.h z)
    (hlow : ∀ W, IsArithVar W m → P ≤ W → I W m L = I W m L') :
    I P (m + 1) (Fin.snoc L A) = I P (m + 1) (Fin.snoc L' A') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«MetricLocal».«step» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_step_07424fff2796
