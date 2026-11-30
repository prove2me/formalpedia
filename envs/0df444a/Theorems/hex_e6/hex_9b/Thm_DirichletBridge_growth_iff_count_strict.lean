-- Prove2me | Theorems.hex_e6.hex_9b.Thm_DirichletBridge_growth_iff_count_strict
-- name    : DirichletBridge.growth_iff_count_strict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:55:13.586068+00:00
-- url     : https://prove2.me/theorems/e69b1c1c-eb84-4efd-bf0c-f4042f1fcccb
-- title:
--   Dirichlet Bridge: growth iff count strict
-- statement:
--   The Dirichlet Bridge construction uses the growth iff count strict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3829-L3838
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3829-L3838

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletBridge
open MeasureTheory Set Real

theorem DirichletBridge.growth_iff_count_strict (eig : ℕ → ℝ) (hmono : Monotone eig)
    (hpos : ∀ j, 1 ≤ j → 0 < eig j)
    (hfin : ∀ E, (countingSet eig E).Finite)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (∀ j, 1 ≤ j → c * j < a * eig j) ↔
      (∀ E, 0 < E → c * count eig E < a * E) := by sorry
