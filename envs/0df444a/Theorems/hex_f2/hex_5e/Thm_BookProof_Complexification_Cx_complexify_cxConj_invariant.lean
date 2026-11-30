-- Prove2me | Theorems.hex_f2.hex_5e.Thm_BookProof_Complexification_Cx_complexify_cxConj_invariant
-- name    : BookProof.Complexification.Cx.complexify_cxConj_invariant
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:48:54.745978+00:00
-- url     : https://prove2.me/theorems/f25e3ca5-ea0a-4e39-8279-7a819b41e0ee
-- title:
--   `BookProof.Complexification.Cx.complexify_cxConj_invariant` (Y : Submodule ℝ W) : ∀ x ∈ complexify Y, cxConj x ∈ complexify Y
-- statement:
--   Prove the following Lean 4 theorem from `ChapterA1b`.
--
--   `BookProof.Complexification.Cx.complexify_cxConj_invariant` (Y : Submodule ℝ W) : ∀ x ∈ complexify Y, cxConj x ∈ complexify Y
--
--   Formalization note: Lean 4 identifier `BookProof.Complexification.Cx.complexify_cxConj_invariant`.

-- Generated from ChapterA1b.lean — theorem BookProof.Complexification.Cx.complexify_cxConj_invariant
import Definitions.hex_79.hex_42.Def_ChapterA
import Mathlib
import Definitions.hex_ea.hex_92.Def_ChapterA1b
import Definitions.hex_99.hex_bf.Def_Complexification
open BookProof.Complexification
open BookProof.Complexification.Cx


open scoped RealInnerProductSpace
open BookProof.ChapterA


variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem BookProof.Complexification.Cx.complexify_cxConj_invariant (Y : Submodule ℝ W) :
    ∀ x ∈ complexify Y, cxConj x ∈ complexify Y := by sorry
