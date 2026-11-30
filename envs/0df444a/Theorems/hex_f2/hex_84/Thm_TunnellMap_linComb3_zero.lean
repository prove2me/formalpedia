-- Prove2me | Theorems.hex_f2.hex_84.Thm_TunnellMap_linComb3_zero
-- name    : TunnellMap.linComb3_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:59:50.765291+00:00
-- url     : https://prove2.me/theorems/f284ae03-484d-5997-a12d-34dabdf8e3af
-- title:
--   Tunnell Map: lin Comb3 zero
-- statement:
--   The Tunnell Map construction uses the lin Comb3 zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/DeterministicFrame.lean#L38-L40
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/DeterministicFrame.lean#L38-L40

import Definitions.hex_33.hex_8f.Def_TunnellMap_OrthogonalFrameExistence
import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
set_option autoImplicit true
open TunnellMap

theorem TunnellMap.linComb3_zero (a b : ℤ) (u v z : Triple) :
    linComb3 a b 0 u v z = span2 a b u v := by sorry
