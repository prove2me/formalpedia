-- Prove2me | Theorems.hex_f6.hex_86.Thm_blockProj_blockProj
-- name    : blockProj_blockProj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:16:14.039907+00:00
-- url     : https://prove2.me/theorems/f686f9d1-6db3-5a81-b852-956528debaa7
-- title:
--   block Proj block Proj: block Proj block Proj
-- statement:
--   The block Proj block Proj construction uses the block Proj block Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4018-L4022
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4018-L4022

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ} {T₀ : F →ₗ[ℂ] F} (hT : T₀.IsSymmetric) (hn : finrank ℂ F = n)

theorem blockProj_blockProj (v w : ℝ) (x : F) :
    blockProj hT hn v (blockProj hT hn w x) = if v = w then blockProj hT hn v x else 0 := by sorry
