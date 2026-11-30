-- Prove2me | Theorems.hex_e6.hex_60.Thm_NRR_FiniteIncidenceCycle_exists_index_ne_zero_of_zeroCount_ne_zero
-- name    : NRR.FiniteIncidenceCycle.exists_index_ne_zero_of_zeroCount_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:35:26.599955+00:00
-- url     : https://prove2.me/theorems/e6601f36-e49e-51ed-a321-64e2ae4c9613
-- title:
--   Finite Incidence Cycle: exists index ne zero of zero Count ne zero
-- statement:
--   A nonzero cycle pairing has at least one top cell with nonzero local index.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteAffineZeroCount.lean#L318-L327
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteAffineZeroCount.lean#L318-L327

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_ad.hex_20.Def_NRR_PrimePolyhedron_FiniteCells
import Definitions.hex_79.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteAffineZeroCount
set_option autoImplicit true
open NRR
open NRR.FiniteIncidenceCycle
variable {R : Type*} [CommRing R]

theorem NRR.FiniteIncidenceCycle.exists_index_ne_zero_of_zeroCount_ne_zero
    {C : FiniteIncidenceCycle R}
    {index : C.TopCell → R}
    (hcount : C.zeroCount index ≠ 0) :
    ∃ c : C.TopCell, index c ≠ 0 := by sorry
