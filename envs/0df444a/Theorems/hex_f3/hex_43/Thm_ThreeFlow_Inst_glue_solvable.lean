-- Prove2me | Theorems.hex_f3.hex_43.Thm_ThreeFlow_Inst_glue_solvable
-- name    : ThreeFlow.Inst.glue_solvable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:16:12.33979+00:00
-- url     : https://prove2.me/theorems/f34383e9-1aa9-590a-89f2-6a646e06b2ba
-- title:
--   Inst: glue solvable
-- statement:
--   The Inst construction uses the glue solvable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L172-L235
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L172-L235

module
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {A : Finset V} {g : E → ZMod 3}

theorem ThreeFlow.Inst.glue_solvable (hI : I.Pre) (hAW : A ⊆ I.W)
    (hg0 : ∀ e ∈ I.M.act, ¬ Inside I.M A e → g e ≠ 0) (hgD : ∀ e ∈ I.M.cut {I.z}, g e = I.D e)
    (hgb : ∀ v, v ∉ A → I.M.bd g v = I.β v) {f2 : E → ZMod 3}
    (hf2 : (I.contrRoot A g).Solvable' f2) : I.Solvable := by sorry
