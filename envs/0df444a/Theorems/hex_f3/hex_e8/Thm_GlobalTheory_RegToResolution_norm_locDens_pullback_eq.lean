-- Prove2me | Theorems.hex_f3.hex_e8.Thm_GlobalTheory_RegToResolution_norm_locDens_pullback_eq
-- name    : GlobalTheory.RegToResolution.norm_locDens_pullback_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:59:20.404812+00:00
-- url     : https://prove2.me/theorems/f3e8d114-9a59-4ae6-a98c-c381f4311610
-- title:
--   Reg To Resolution: norm loc Dens pullback eq
-- statement:
--   The Reg To Resolution construction uses the norm loc Dens pullback eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableSetInterPreimage.lean#L74-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableSetInterPreimage.lean#L74-L143

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RegToResolution
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.TruncCoord
open scoped ENNReal
noncomputable section

theorem GlobalTheory.RegToResolution.norm_locDens_pullback_eq {d n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : FinHolAtlas d X) (Z : Set X) (ψ : OpenPartialHomeomorph X (Fin d → ℂ))
    (B : FinHolAtlas n Y) (μ : Y → X) (hμ : HoloMap B A μ) (Φ : LocPot X) (j : Fin B.n)
    (w : Fin n → ℂ) (hψ : IsStraightening A Z n ψ) (hZ : Set.range μ ⊆ Z)
    (hw : w ∈ (B.chart j).target) (hwψ : μ ((B.chart j).symm w) ∈ ψ.source)
    (hsm : ∃ O : Set X, IsOpen O ∧ μ ((B.chart j).symm w) ∈ O ∧
      A.SmoothOn O (Φ.φ (μ ((B.chart j).symm w)))) :
    ‖locDens B (fun _ => Φ.pullback μ hμ.1) j w‖ =
      Complex.normSq (ReciprocityTheory.AnForm.A.jacC
        (fun w' => truncCoord n d (ψ (μ ((B.chart j).symm w')))) w).det *
      ‖paramDens n Φ ψ (truncCoord n d (ψ (μ ((B.chart j).symm w))))‖ := by sorry
