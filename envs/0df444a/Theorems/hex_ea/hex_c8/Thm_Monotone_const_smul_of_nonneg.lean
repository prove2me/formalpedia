-- Prove2me | Theorems.hex_ea.hex_c8.Thm_Monotone_const_smul_of_nonneg
-- name    : Monotone.const_smul_of_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:10:54.744428+00:00
-- url     : https://prove2.me/theorems/eac8db25-49cf-4701-83e4-05eef94a6775
-- title:
--   Monotone: const smul of nonneg
-- statement:
--   The source theorem `Monotone.const_smul_of_nonneg` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Algebra.lean#L13-L17

import Mathlib.LinearAlgebra.Dimension.Finite

theorem Monotone.const_smul_of_nonneg {ι α M : Type*} [Preorder ι] [Preorder α] [Preorder M]
    [Zero α] [SMul α M] [PosSMulMono α M] {f : ι → M} (hf : Monotone f) {c : α} (hc : 0 ≤ c) :
    Monotone fun i ↦ c • f i := by sorry
