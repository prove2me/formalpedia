-- Prove2me | Theorems.hex_dd.hex_dc.Thm_DirectedMap_Dihomotopy_trans_apply
-- name    : DirectedMap.Dihomotopy.trans_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:25:53.343138+00:00
-- url     : https://prove2.me/theorems/dddc985e-218d-51c3-ad93-d9b17353bc54
-- title:
--   Dihomotopy: trans apply
-- statement:
--   The Dihomotopy construction uses the trans apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_homotopy.lean#L398-L406
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_homotopy.lean#L398-L406

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_1c.hex_bc.Def_Lean4_stretch_path
import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
set_option autoImplicit true
noncomputable section
open DirectedMap
open DirectedMap DirectedUnitInterval
open unitIAux
open scoped unitInterval
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [DirectedSpace X] [DirectedSpace Y] [DirectedSpace Z]
open DirectedMap.Dihomotopy
variable {f₀ f₁ : D(X, Y)}

theorem DirectedMap.Dihomotopy.trans_apply {f₀ f₁ f₂ : D(X, Y)} (F : Dihomotopy f₀ f₁) (G : Dihomotopy f₁ f₂) (x : I × X) :
  (F.trans G) x =
  if h : (x.1 : ℝ) ≤ 1/2 then
    F (⟨2 * x.1, (unitInterval.mul_pos_mem_iff two_pos).2 ⟨x.1.2.1, h⟩⟩, x.2)
  else
    G (⟨2 * x.1 - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, x.1.2.2⟩⟩, x.2) := by sorry
