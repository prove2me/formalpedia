-- Prove2me | Theorems.hex_e6.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_chart_compat
-- name    : GlobalTheory.CompanionTheory.Ar.ClSch.chart_compat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:32:44.366532+00:00
-- url     : https://prove2.me/theorems/e6f316d1-eba1-4a57-b161-e13f20ae567f
-- title:
--   Cl Sch: chart compat
-- statement:
--   The Cl Sch construction uses the chart compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L660-L669
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L660-L669

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}

theorem GlobalTheory.CompanionTheory.Ar.ClSch.chart_compat {c d : κ} (hc : x c ≠ 0) (hd : x d ≠ 0) :
    Spec.map (CommRingCat.ofHom (chartVal (coord (o := o) (x := x) c) (unit_coord hc))) ≫
        Proj.awayι (grading o x) (coord c) (coord_mem c) one_pos =
      Spec.map (CommRingCat.ofHom (chartVal (coord (o := o) (x := x) d) (unit_coord hd))) ≫
        Proj.awayι (grading o x) (coord d) (coord_mem d) one_pos := by sorry
