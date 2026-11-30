-- Prove2me | Theorems.hex_e6.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_errW_le_7b3b4c954bbd
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_errW_le_7b3b4c954bbd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:44.380771+00:00
-- url     : https://prove2.me/theorems/e6eeb005-e43e-56e5-8ba9-bd4988f94b40
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error err W le 7b3b4c954bbd: P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error err W le 7b3b4c954bbd
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error err W le 7b3b4c954bbd construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error err W le 7b3b4c954bbd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassError.lean#L214-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassError.lean#L214-L238

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_63.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassError
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Definitions.hex_b5.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassError
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPosPot HoloMap mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
variable {D : ℕ} {W : Type} [TopologicalSpace W]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_errW_le_7b3b4c954bbd [CompactSpace W] [T2Space W] (S : UIData D W) (a : ℕ) (ha : a < D + 1)
    {t₀ t : ℝ} (ht : 0 < t) (htt : t ≤ t₀) (h0 : S.ell₀ ≤ ell t₀) (he : Real.exp 1 ≤ ell t₀) :
    S.errW a ha t₀ t ≤ nearBound S.C t₀ * mInt S.A (mixedForms S.Om.pot S.th a) (fun _ => 1) +
      |S.C₁| * (|S.CE| * (Real.log (ell t₀) ^ (D + 1 + 1) / ell t₀)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«GreenMassError».«errW_le» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_errW_le_7b3b4c954bbd
