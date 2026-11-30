-- Prove2me | Theorems.hex_e2.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Ratio_hf_sum_left
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.Ratio.hf_sum_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:50:16.6871+00:00
-- url     : https://prove2.me/theorems/e2e1cbd8-34fd-4ac0-9e32-c3c0883df25f
-- title:
--   Ratio: hf sum left
-- statement:
--   The Ratio construction uses the hf sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatGenFrameIndependent.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatGenFrameIndependent.lean#L14-L17

import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_c2.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodHermitianTypeCompatibilityStatement
import Definitions.hex_93.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodEigenFrameStatement
import Definitions.hex_7c.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianPeriodLinearAlgebraStatement
import Definitions.hex_d6.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatGenFrameIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Ratio
open Matrix
local notation "HF" => ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm

theorem GlobalTheory.CompanionTheory.Ar.Flat.Ratio.hf_sum_left {g : ℕ} {κ : Type*} [Fintype κ] (Hm : Matrix (Fin g) (Fin g) ℂ)
    (c : κ → ℂ) (V : κ → Fin g → ℂ) (w : Fin g → ℂ) :
    HF Hm (∑ i, c i • V i) w = ∑ i, c i * HF Hm (V i) w := by sorry
