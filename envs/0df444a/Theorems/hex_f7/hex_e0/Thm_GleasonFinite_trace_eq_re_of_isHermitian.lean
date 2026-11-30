-- Prove2me | Theorems.hex_f7.hex_e0.Thm_GleasonFinite_trace_eq_re_of_isHermitian
-- name    : GleasonFinite.trace_eq_re_of_isHermitian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:35:09.858158+00:00
-- url     : https://prove2.me/theorems/f7e09f9d-0485-45e8-b905-fabcc695baeb
-- title:
--   Gleason Finite: trace eq re of is Hermitian
-- statement:
--   The trace of a Hermitian matrix is real.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Bridge.lean#L75-L79
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Bridge.lean#L75-L79

module
public import Definitions.hex_59.hex_be.Def_GleasonFinite_Defs
public import Definitions.hex_27.hex_c1.Def_GleasonFinite_Gleason_Core
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Definitions.hex_40.hex_83.Def_GleasonFinite_Bridge
set_option autoImplicit false
@[expose] public section
public section
open LeanEval.Analysis Module
open scoped ComplexOrder
open GleasonFinite
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

theorem GleasonFinite.trace_eq_re_of_isHermitian {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) : M.trace = (M.trace.re : ℂ) := by sorry
