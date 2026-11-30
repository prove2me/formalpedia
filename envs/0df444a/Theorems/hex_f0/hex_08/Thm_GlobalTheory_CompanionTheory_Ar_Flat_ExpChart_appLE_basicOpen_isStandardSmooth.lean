-- Prove2me | Theorems.hex_f0.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_appLE_basicOpen_isStandardSmooth
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.appLE_basicOpen_isStandardSmooth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:05:18.035806+00:00
-- url     : https://prove2.me/theorems/f008b5cd-4420-4729-a35f-dadc7d291033
-- title:
--   Exp Chart: app LE basic Open is Standard Smooth
-- statement:
--   The Exp Chart construction uses the app LE basic Open is Standard Smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AppLEBasicOpenIsStandardSmooth.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AppLEBasicOpenIsStandardSmooth.lean#L17-L24

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAffineLieBasisBaseChange
import Definitions.hex_99.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AppLEBasicOpenIsStandardSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpChart

theorem GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.appLE_basicOpen_isStandardSmooth {X Y : Scheme.{0}} (p : Y ⟶ X) {U : X.Opens} (hU : IsAffineOpen U)
    {V : Y.Opens} (hV : IsAffineOpen V) (e : V ≤ p ⁻¹ᵁ U) (h : (p.appLE U V e).hom.IsStandardSmooth) (a : Γ(X, U))
    (e' : Y.basicOpen (p.appLE U V e a) ≤ p ⁻¹ᵁ X.basicOpen a) :
    (p.appLE (X.basicOpen a) (Y.basicOpen (p.appLE U V e a)) e').hom.IsStandardSmooth := by sorry
