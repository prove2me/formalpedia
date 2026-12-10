-- Prove2me | Theorems.hex_fe.hex_be.Thm_UnitalMIP_tensorPow_transpose
-- name    : UnitalMIP.tensorPow_transpose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T09:35:05.677006+00:00
-- url     : https://prove2.me/theorems/febedd87-6175-52ce-836b-d28f71a7be57
-- title:
--   Lemma `UnitalMIP.tensorPow_transpose`
-- statement:
--   The Lean lemma `UnitalMIP.tensorPow_transpose`, in the vocabulary of the MIP* mission (Dong, Jiang, Qin, Yao, Zhou, arXiv:2609.39318).
--
--   (tensorPow ψ n)ᵀ = tensorPow ψᵀ n
-- source:
--   arXiv:2609.39318, Section 2 -- tensor-power identities for states and for the maximally entangled operator.

import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open UnitalMIP
open scoped Matrix MatrixOrder ComplexOrder

theorem UnitalMIP.tensorPow_transpose {dA dB : Type}
    (ψ : Matrix (dA × dB) (dA × dB) ℂ) (n : ℕ) : (tensorPow ψ n)ᵀ = tensorPow ψᵀ n := by sorry
