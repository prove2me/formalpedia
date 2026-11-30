-- Prove2me | Theorems.hex_e2.hex_b9.Thm_PaperI_Split_residual_of_mem_Hi
-- name    : PaperI.Split.residual_of_mem_Hi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:43:49.812292+00:00
-- url     : https://prove2.me/theorems/e2b9b568-1b26-5a77-a3c6-85b1f276889b
-- title:
--   Split: residual of mem Hi
-- statement:
--   On `H` the residual capacity vanishes: `κ_e ≥ 1 ⟹ r_e = max(1-κ_e,0) = 0`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1017-L1020
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1017-L1020

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)

theorem PaperI.Split.residual_of_mem_Hi (e : CliqueEdge G) (he : e ∈ Hi G) : residual G e = 0 := by sorry
