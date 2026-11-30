-- Prove2me | Theorems.hex_dc.hex_46.Thm_QEC_Coding_HypergraphProduct_mem_secondTransposeCode_iff
-- name    : QEC.Coding.HypergraphProduct.mem_secondTransposeCode_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T13:51:43.48852+00:00
-- url     : https://prove2.me/theorems/dc461aae-eb22-4ffc-a68c-f81ad6e3f314
-- title:
--   Hypergraph Product: mem second Transpose Code iff
-- statement:
--   The Hypergraph Product construction uses the mem second Transpose Code iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HypergraphProduct/Parameters.lean#L88-L96
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HypergraphProduct/Parameters.lean#L88-L96

import Definitions.hex_a8.hex_42.Def_QEC_Coding_HypergraphProduct_Core
import Definitions.hex_e0.hex_c2.Def_QEC_Coding_CSS_ParityChecks
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_ff.hex_5b.Def_QEC_Coding_HypergraphProduct_Parameters
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HypergraphProduct
universe u v

theorem QEC.Coding.HypergraphProduct.mem_secondTransposeCode_iff
    {F : Type v} {rowOne colOne rowTwo colTwo : Type u}
    [Field F] [Fintype F]
    [Fintype rowTwo] [DecidableEq rowTwo]
    [Fintype colTwo] [DecidableEq colTwo]
    (D : Data F rowOne colOne rowTwo colTwo) (x : Word F rowTwo) :
    x ∈ (secondTransposeCode D).carrier ↔
      Matrix.toLin' D.second.transpose x = 0 := by sorry
