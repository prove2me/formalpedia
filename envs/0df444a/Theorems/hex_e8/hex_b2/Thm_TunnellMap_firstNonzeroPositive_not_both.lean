-- Prove2me | Theorems.hex_e8.hex_b2.Thm_TunnellMap_firstNonzeroPositive_not_both
-- name    : TunnellMap.firstNonzeroPositive_not_both
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:56:49.879356+00:00
-- url     : https://prove2.me/theorems/e8b2b802-fa8e-549a-9b0c-e7ecc511fa4c
-- title:
--   Tunnell Map: first Nonzero Positive not both
-- statement:
--   The Tunnell Map construction uses the first Nonzero Positive not both property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/PrimitiveDirection.lean#L236-L240
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/PrimitiveDirection.lean#L236-L240

import Definitions.hex_45.hex_ea.Def_TunnellMap_AffineLattice
import Definitions.hex_a4.hex_52.Def_TunnellMap_Antipodal
import Definitions.hex_a4.hex_0b.Def_TunnellMap_PrimitiveDirection
set_option autoImplicit true
open TunnellMap
open Polynomial

theorem TunnellMap.firstNonzeroPositive_not_both (v : Triple) :
    ¬ (FirstNonzeroPositive v ∧ FirstNonzeroPositive (negTriple v)) := by sorry
