-- Prove2me | Theorems.hex_f3.hex_e4.Thm_GlobalTheory_MixDens_formMat_extTrace_base
-- name    : GlobalTheory.MixDens.formMat_extTrace_base
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:40:09.410559+00:00
-- url     : https://prove2.me/theorems/f3e4d75e-a691-5fe4-82bf-50153872f29d
-- title:
--   Mix Dens: form Mat ext Trace base
-- statement:
--   The Mix Dens construction uses the form Mat ext Trace base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagMatrixPullbackChart.lean#L37-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagMatrixPullbackChart.lean#L37-L63

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_7b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixPullbackChart
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open GlobalTheory.VBExt (AdaptedChart)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
open GlobalTheory GlobalTheory.MixDens
variable {ι : Type} {r : ι → ℕ} {d : ℕ} (e : Fin (d + 1) ≃ Option (Σ a, Low (r a)))

theorem GlobalTheory.MixDens.formMat_extTrace_base {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
    {K : V 1 → Matrix (m ⊕ l) (m ⊕ l) ℂ} {v : V (d + 1)} (h : MContDiffAt 1 K (base e v))
    (hp : ∀ᶠ x in 𝓝 (base e v), (K x).PosDef) :
    formMat (extTrace (fun x => K (base e x)) v) =
      ((Real.pi * (2 * diagVal (extTrace K (base e v)) (EuclideanSpace.single 0 1)) : ℝ) : ℂ) •
        diagonal fun j => (baseDiag (e j) : ℂ) := by sorry
