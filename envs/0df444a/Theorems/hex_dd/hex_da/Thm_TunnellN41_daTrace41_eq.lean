-- Prove2me | Theorems.hex_dd.hex_da.Thm_TunnellN41_daTrace41_eq
-- name    : TunnellN41.daTrace41_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:12:08.21091+00:00
-- url     : https://prove2.me/theorems/dddaa14a-e836-55ca-b9c8-ed42e8531423
-- title:
--   Tunnell N41: da Trace41 eq
-- statement:
--   **The six proposals of the `n = 41` run.**
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L266-L275
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L266-L275

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41

theorem TunnellN41.daTrace41_eq :
    daTrace41 =
      [⟨(-2, -5, -2), (-4, -3, 0), (5, 1, -1, -1), -1, true⟩,
       ⟨(-2, -5, 2), (-4, -3, 0), (5, 1, -1, 1), -1, false⟩,
       ⟨(-2, 5, -2), (0, -3, 4), (5, 1, -1, -1), 1, true⟩,
       ⟨(-2, 5, 2), (0, -3, -4), (5, 1, -1, 1), 1, true⟩,
       ⟨(-2, -5, 2), (0, -3, 4), (5, 1, 1, 1), -1, false⟩,
       ⟨(-2, -5, 2), (-4, 3, 0), (20, 1, -4, 1), -1, true⟩] := by sorry
