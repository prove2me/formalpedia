-- Prove2me | Theorems.hex_ec.hex_af.Thm_PolyaBridge_CoreMinmax_form_energy_bound_of_rayleigh_le
-- name    : PolyaBridge.CoreMinmax.form_energy_bound_of_rayleigh_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:06:11.366134+00:00
-- url     : https://prove2.me/theorems/ecaf7109-dee9-5497-afac-72e3e8884c5b
-- title:
--   Core Minmax: form energy bound of rayleigh le
-- statement:
--   The Core Minmax construction uses the form energy bound of rayleigh le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5413-L5430
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5413-L5430

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.CoreMinmax
open Set Filter Topology
open scoped InnerProductSpace
variable {V H : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem PolyaBridge.CoreMinmax.form_energy_bound_of_rayleigh_le (B : V →L[ℝ] V →L[ℝ] ℝ)
    (J : V →L[ℝ] H) (hJ : Function.Injective J) {v : V} {A : ℝ}
    (hA : 0 ≤ A) (hRayleigh : formRayleigh B J v ≤ ENNReal.ofReal A) :
    B v v ≤ A * ‖J v‖ ^ 2 := by sorry
