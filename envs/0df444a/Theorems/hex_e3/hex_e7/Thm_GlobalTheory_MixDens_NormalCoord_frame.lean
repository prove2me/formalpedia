-- Prove2me | Theorems.hex_e3.hex_e7.Thm_GlobalTheory_MixDens_NormalCoord_frame
-- name    : GlobalTheory.MixDens.NormalCoord.frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:40:21.072386+00:00
-- url     : https://prove2.me/theorems/e3e75194-829c-5bf6-b8a2-f30620e1e713
-- title:
--   Normal Coord: frame
-- statement:
--   The Normal Coord construction uses the frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacobianDensityHermitianMetrics.lean#L198-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacobianDensityHermitianMetrics.lean#L198-L231

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_dd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernOneEqNegDdcLogDet
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensDetWeightEqNegLeviLog
import Definitions.hex_2d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetBlockChangeOfBasisViaTwoFamiliesImplicit
import Definitions.hex_29.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_LminorMapConj
import Definitions.hex_ca.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityUnipotentProductStatement
import Definitions.hex_99.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTriangularConjugateEqDiagonalRatioStatement
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdbarLogDetSubmatrixCurvatureStatement
import Definitions.hex_1c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionTraceSubmatrixConnectionStatement
import Definitions.hex_ff.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagonalEntryConjugateStatement
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MixDens GlobalTheory.MixDens.NormalCoord
variable {m : ℕ}

theorem GlobalTheory.MixDens.NormalCoord.frame {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] (Gm : V 1 → Matrix (Fin k) (Fin k) ℂ) (z : V 1) (hG : MContDiffAt 2 Gm z)
    (hGp : ∀ᶠ u in 𝓝 z, (Gm u).PosDef) (bL : E →L[ℂ] V 1) (X : E → Matrix (Fin k) (Fin k) ℂ)
    (hX : ∀ b c, ContDiff ℂ 2 (fun v => X v b c)) (p : E) (hbp : bL p = z)
    (T : Matrix (Fin k) (Fin k) ℂ) (hXu : IsUnit (X p * T).det) :
    MContDiffAt 2 (fun v => chg (X v * T) (Gm (bL v))) p ∧
      (∀ᶠ v in 𝓝 p, (chg (X v * T) (Gm (bL v))).PosDef) ∧
      (∀ ξ, conn (fun v => chg (X v * T) (Gm (bL v))) p ξ =
        (X p * T)⁻¹ * (conn Gm z (bL ξ) * (X p * T) + mdel X p ξ * T)) ∧
      ∀ ξ η, curv (fun v => chg (X v * T) (Gm (bL v))) p ξ η =
        (X p * T)⁻¹ * curv Gm z (bL ξ) (bL η) * (X p * T) := by sorry
