-- Prove2me | Theorems.hex_fe.hex_1a.Thm_ErdosPaperI_FiniteLP_fg_cone_isClosed
-- name    : ErdosPaperI.FiniteLP.fg_cone_isClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:42:00.061607+00:00
-- url     : https://prove2.me/theorems/fe1afb96-4cd8-4a3e-a5f9-2cccd072e26b
-- title:
--   Finite LP: fg cone is Closed
-- statement:
--   The finitely generated cone `{∑ k c k • v k : c ≥ 0}` is closed.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/FiniteLPDuality.lean#L169-L188
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/FiniteLPDuality.lean#L169-L188

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators InnerProductSpace
open Finset
open FiniteLP

theorem ErdosPaperI.FiniteLP.fg_cone_isClosed {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (v : κ → EuclideanSpace ℝ ι) :
    IsClosed {y : EuclideanSpace ℝ ι | ∃ c : κ → ℝ, (∀ k, 0 ≤ c k) ∧ ∑ k, c k • v k = y} := by sorry

alias «FiniteLP».«fg_cone_isClosed» := ErdosPaperI.FiniteLP.fg_cone_isClosed
