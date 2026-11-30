-- Prove2me | Theorems.hex_e3.hex_bf.Thm_SoficGroups_matchedCore_missing_card_le_symmDiff
-- name    : SoficGroups.matchedCore_missing_card_le_symmDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:19.258421+00:00
-- url     : https://prove2.me/theorems/e3bf9287-3b33-4a8d-89f6-b0cbcdb402cf
-- title:
--   SoficGroups.matchedCore_missing_card_le_symmDiff
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open Filter Topology
universe u v w
open scoped Pointwise commutatorElement symmDiff

theorem SoficGroups.matchedCore_missing_card_le_symmDiff
    {V : Type*} [DecidableEq V] {U : Finset V}
    (P : Finpartition U) (R : Finset (Finset V))
    (hR : R ⊆ P.parts) (D : Finset V → Finset V) :
    (U \ matchedCore R D).card ≤
      (U \ matchedRetainedSupport R).card +
        ∑ C ∈ R, (C ∆ D C).card := by sorry
