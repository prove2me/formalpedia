-- Prove2me | Theorems.hex_f4.hex_d8.Thm_mem_orthogonal_of_eigen
-- name    : mem_orthogonal_of_eigen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:02.295802+00:00
-- url     : https://prove2.me/theorems/f4d8a8fc-b817-5d05-a3f5-48b77b99d196
-- title:
--   mem orthogonal of eigen: mem orthogonal of eigen
-- statement:
--   A unitary operator maps the orthogonal complement of an eigenspace into itself.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3462-L3469
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3462-L3469

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem mem_orthogonal_of_eigen {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) {e : ℂ}
    (he : ‖e‖ = 1) {K : Submodule ℂ E} (heig : ∀ k ∈ K, U k = e • k) {x : E} (hx : x ∈ Kᗮ) :
    U x ∈ Kᗮ := by sorry
