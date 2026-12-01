-- Prove2me | Theorems.hex_f7.hex_39.Thm_ThreeFlow_Inst_contrRoot_good
-- name    : ThreeFlow.Inst.contrRoot_good
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:16:04.672366+00:00
-- url     : https://prove2.me/theorems/f739b107-6936-5ead-be74-f1e9b26feccc
-- title:
--   Inst: contr Root good
-- statement:
--   The Inst construction uses the contr Root good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L90-L144
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L90-L144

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

theorem ThreeFlow.Inst.contrRoot_good (hI : I.Pre) (hAW : A ⊆ I.W)
    (hg0 : ∀ e ∈ I.M.act, ¬ Inside I.M A e → g e ≠ 0)
    (hgb : ∀ v, v ∉ A → I.M.bd g v = I.β v) (htight : RootOK (I.d A) (-I.bs A))
    (hcuts : ∀ B ⊆ A, B.Nonempty → B ≠ A → CutOK (I.d B) (I.bs B)) :
    (I.contrRoot A g).Good := by sorry
