-- Prove2me | Theorems.hex_f7.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Fl_FlatModel_not_isLineFn_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.FlatModel.not_isLineFn_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:11:11.274869+00:00
-- url     : https://prove2.me/theorems/f7ee1ec9-a8e3-471f-9494-05a4316462af
-- title:
--   Flat Model: not is Line Fn zero
-- statement:
--   The Flat Model construction uses the not is Line Fn zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NotIsLineFnZero.lean#L76-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NotIsLineFnZero.lean#L76-L77

import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_f8.hex_dc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsLineFnZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.FlatModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
variable {U : Set (Xo.XF c)} {τ : E →+* ℂ} {φ : FrameFn Xo c} {a : c.F}

theorem GlobalTheory.CompanionTheory.Ar.Fl.FlatModel.not_isLineFn_zero {F : Type} [Field F] {β : c.F →+* F} {y : Sp F ⟶ Xo.XF c} {v w}
    (h : IsFramed U τ β y v w) : ¬ IsLineFn U τ (fun _ _ _ _ _ => 0) := by sorry
