-- Prove2me | Theorems.hex_dc.hex_e5.Thm_kyFan_conj_le
-- name    : kyFan_conj_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:17:50.014649+00:00
-- url     : https://prove2.me/theorems/dce5258c-6f09-5d8a-9f60-568c3ddc3399
-- title:
--   ky Fan conj le: ky Fan conj le
-- statement:
--   The ky Fan conj le construction uses the ky Fan conj le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L910-L915
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L910-L915

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem kyFan_conj_le {M : E →L[ℂ] E} (hM : M ∈ unitary (E →L[ℂ] E)) (m : ℕ) (A : E →L[ℂ] E) :
    kyFan m (M * A * star M) ≤ kyFan m A := by sorry
