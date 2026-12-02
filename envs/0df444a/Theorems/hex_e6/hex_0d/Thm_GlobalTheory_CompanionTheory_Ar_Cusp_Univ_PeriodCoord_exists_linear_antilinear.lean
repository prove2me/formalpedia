-- Prove2me | Theorems.hex_e6.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Univ_PeriodCoord_exists_linear_antilinear
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Univ.PeriodCoord.exists_linear_antilinear
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T17:30:51.460795+00:00
-- url     : https://prove2.me/theorems/e60d267c-46f6-5c67-8576-7dc9357902cb
-- title:
--   Period Coord: exists linear antilinear
-- statement:
--   The Period Coord construction uses the exists linear antilinear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SiegelNormalFormOfHermitian.lean#L53-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SiegelNormalFormOfHermitian.lean#L53-L78

import Mathlib
import Definitions.hex_48.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BigZe
import Definitions.hex_57.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelNormalFormOfHermitian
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
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.Cusp.Univ
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Univ GlobalTheory.CompanionTheory.Ar.Cusp.Univ.PeriodCoord
variable {I : Type} [Fintype I] [DecidableEq I]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Univ.PeriodCoord.exists_linear_antilinear (L : (I → ℂ) →ₗ[ℝ] (I → ℂ)) :
    ∃ M D : Matrix I I ℂ, ∀ z, L z = M *ᵥ z + D *ᵥ star z := by sorry
