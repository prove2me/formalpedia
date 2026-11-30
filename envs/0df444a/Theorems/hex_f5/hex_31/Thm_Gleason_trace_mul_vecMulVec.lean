-- Prove2me | Theorems.hex_f5.hex_31.Thm_Gleason_trace_mul_vecMulVec
-- name    : Gleason.trace_mul_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:46:54.313128+00:00
-- url     : https://prove2.me/theorems/f531a662-92cf-4371-8007-bc0f4ac26a29
-- title:
--   Gleason: trace mul vec Mul Vec
-- statement:
--   **`Tr(R · |v⟩⟨v|) = ⟨v, R v⟩`.** The trace against a rank-one projector is the quadratic
--   form.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L467-L471
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L467-L471

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate
open Gleason
variable {N : ℕ}

theorem Gleason.trace_mul_vecMulVec (R : Matrix (Fin N) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin N)) :
    (R * Matrix.vecMulVec (⇑v) (star ⇑v)).trace = star (⇑v) ⬝ᵥ (R *ᵥ (⇑v)) := by sorry
