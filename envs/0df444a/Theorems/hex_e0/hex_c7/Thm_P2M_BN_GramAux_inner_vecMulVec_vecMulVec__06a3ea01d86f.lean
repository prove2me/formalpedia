-- Prove2me | Theorems.hex_e0.hex_c7.Thm_P2M_BN_GramAux_inner_vecMulVec_vecMulVec__06a3ea01d86f
-- name    : P2M_BN_GramAux_inner_vecMulVec_vecMulVec__06a3ea01d86f
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:39:49.924789+00:00
-- url     : https://prove2.me/theorems/e0c7abdc-b8d2-56ff-b3af-f8fd9690b58c
-- title:
--   P2 M BN Gram Aux inner vec Mul Vec vec Mul Vec  06a3ea01d86f: P2 M BN Gram Aux inner vec Mul Vec vec Mul Vec  06a3ea01d86f
-- statement:
--   The P2 M BN Gram Aux inner vec Mul Vec vec Mul Vec  06a3ea01d86f construction uses the P2 M BN Gram Aux inner vec Mul Vec vec Mul Vec  06a3ea01d86f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L367-L370
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L367-L370

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
open BN.GramAux
open Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section

theorem P2M_BN_GramAux_inner_vecMulVec_vecMulVec__06a3ea01d86f (u v : n → ℝ) :
    inner (vecMulVec u u) (vecMulVec v v) = (u ⬝ᵥ v) ^ 2 := by sorry

alias «BN».«GramAux».«inner_vecMulVec_vecMulVec'» := P2M_BN_GramAux_inner_vecMulVec_vecMulVec__06a3ea01d86f
