-- Prove2me | Theorems.hex_fd.hex_1c.Thm_TunnellN41_daTrace41_accepted_image
-- name    : TunnellN41.daTrace41_accepted_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:54:49.271256+00:00
-- url     : https://prove2.me/theorems/fd1c0d85-2b1e-5975-ba0a-10ccc692284c
-- title:
--   Tunnell N41: da Trace41 accepted image
-- statement:
--   **The trace computes the map.**
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L297-L316
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L297-L316

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41

theorem TunnellN41.daTrace41_accepted_image (p : BRep 41)
    (e : DAEvent) (he : e ∈ daTrace41) (hacc : e.accepted = true)
    (hp : p.1 = unliftSource e.proposer) :
    (tunnellMap41 p).1 = unliftTarget (scaleTriple e.sign e.target) := by sorry
