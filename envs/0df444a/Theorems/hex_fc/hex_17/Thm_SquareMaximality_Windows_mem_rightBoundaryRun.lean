-- Prove2me | Theorems.hex_fc.hex_17.Thm_SquareMaximality_Windows_mem_rightBoundaryRun
-- name    : SquareMaximality.Windows.mem_rightBoundaryRun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:15.604073+00:00
-- url     : https://prove2.me/theorems/fc173b5b-aa51-5e17-b76e-92cf2a0ca3f5
-- title:
--   Windows: mem right Boundary Run
-- statement:
--   The Windows construction uses the mem right Boundary Run property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L82-L84
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L82-L84

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows

theorem SquareMaximality.Windows.mem_rightBoundaryRun {L x : ℕ} {B : Finset ℕ} :
    x ∈ rightBoundaryRun L B ↔ x ≤ L ∧ Finset.Icc x L ⊆ B := by sorry
