-- Prove2me | Theorems.hex_f9.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BallHess_hP_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.BallHess.hP_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:09:33.036149+00:00
-- url     : https://prove2.me/theorems/f9aae4f2-e6b1-553d-813b-377e55d30687
-- title:
--   Ball Hess: h P eq
-- statement:
--   The Ball Hess construction uses the h P eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereDensityOfBallPotential.lean#L151-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereDensityOfBallPotential.lean#L151-L180

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_f2.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ComplexHessianTransposeIsHermitian
import Definitions.hex_84.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityOfBallPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BallHess

theorem GlobalTheory.CompanionTheory.Ar.Cusp.BallHess.hP_eq {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (Z U V : Matrix a b ℂ) (Ai : Matrix b b ℂ) (Bi : Matrix a a ℂ) (hAi : Ai = (1 - Zᴴ * Z)⁻¹) (hA : Aiᴴ = Ai)
    (hB : Bi = 1 + Z * Ai * Zᴴ) :
    hP Z U V = 2 * (trace (Ai * Zᴴ * U * Ai * Zᴴ * V) + trace (Ai * Vᴴ * Bi * U)).re := by sorry
