-- Prove2me | Theorems.hex_ec.hex_7b.Thm_GlobalTheory_MixDens_isSesq_extTrace
-- name    : GlobalTheory.MixDens.isSesq_extTrace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:47:44.188196+00:00
-- url     : https://prove2.me/theorems/ec7b11df-ac7c-5967-b66b-3e87e31466e5
-- title:
--   Mix Dens: is Sesq ext Trace
-- statement:
--   The Mix Dens construction uses the is Sesq ext Trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarHermitianFormLineFrameBound.lean#L50-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarHermitianFormLineFrameBound.lean#L50-L62

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_88.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDbarQuotientFormBound
import Definitions.hex_da.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDbarFormSubLogMetricLe
import Definitions.hex_05.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceNonnegOfPosFrame
import Definitions.hex_8a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarHermitianFormLineFrameBound
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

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
open GlobalTheory GlobalTheory.MixDens
open GlobalTheory.CurveDens ComplexConjugate

theorem GlobalTheory.MixDens.isSesq_extTrace {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
    {K : E → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : E} (h : MContDiffAt 1 K z)
    (hp : ∀ᶠ x in 𝓝 z, (K x).PosDef) : IsSesq (extTrace K z) := by sorry
