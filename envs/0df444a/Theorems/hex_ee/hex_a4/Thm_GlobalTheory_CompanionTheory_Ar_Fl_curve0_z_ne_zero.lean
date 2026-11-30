-- Prove2me | Theorems.hex_ee.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_Fl_curve0_z_ne_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.curve0_z_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:30:44.155945+00:00
-- url     : https://prove2.me/theorems/eea4aec9-90c5-5fa8-94bf-fe42186dc407
-- title:
--   Fl: curve0 z ne zero
-- statement:
--   The Fl construction uses the curve0 z ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CurveZNeZero.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CurveZNeZero.lean#L11-L12

import Mathlib
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_a9.hex_1b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_CurveZNeZero
import Definitions.hex_1d.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveZNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl

theorem GlobalTheory.CompanionTheory.Ar.Fl.curve0_z_ne_zero : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (ρ : ℂ) (Z : Curve0 H ρ), Z.z ≠ 0 := by sorry
