-- Prove2me | Theorems.hex_e4.hex_3c.Thm_Auto_aux_doublyCancellativeCSRawFubiniIntegrand_comp_reorder
-- name    : Auto.aux_doublyCancellativeCSRawFubiniIntegrand_comp_reorder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:56.472704+00:00
-- url     : https://prove2.me/theorems/e43cd23f-ee87-5f98-822b-880423333093
-- title:
--   Auto: aux doubly Cancellative CSRaw Fubini Integrand comp reorder
-- statement:
--   Pointwise compatibility of the raw Fubini reassociation with the doubled
--   base integrand. This is the product splitting immediately before the two
--   scalar brackets in the manuscript.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8423-L8438
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8423-L8438

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_doublyCancellativeCSRawFubiniIntegrand_comp_reorder (k : ℕ)
    (rho : KKernel (k + 1)) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    aux_doublyCancellativeCSRawFubiniIntegrand k rho phi F ∘
      aux_doublyCancellativeCSRawFubiniReorder k =
      aux_doublyCancellativeCSRawBaseIntegrand k rho phi F := by sorry
