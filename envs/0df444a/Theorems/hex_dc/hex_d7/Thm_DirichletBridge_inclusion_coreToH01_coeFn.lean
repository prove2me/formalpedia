-- Prove2me | Theorems.hex_dc.hex_d7.Thm_DirichletBridge_inclusion_coreToH01_coeFn
-- name    : DirichletBridge.inclusion_coreToH01_coeFn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:03:42.291951+00:00
-- url     : https://prove2.me/theorems/dcd7d4dc-8cee-56e6-816c-5f072a8c62d8
-- title:
--   Dirichlet Bridge: inclusion core To H01 coe Fn
-- statement:
--   The Dirichlet Bridge construction uses the inclusion core To H01 coe Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4227-L4231
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4227-L4231

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace

theorem DirichletBridge.inclusion_coreToH01_coeFn (Ω : Set ℂ) (u : SmoothCore Ω) :
    (inclusion Ω (coreToH01 Ω u) : ℂ → ℝ) =ᵐ[volume.restrict Ω] (u : ℂ → ℝ) := by sorry
