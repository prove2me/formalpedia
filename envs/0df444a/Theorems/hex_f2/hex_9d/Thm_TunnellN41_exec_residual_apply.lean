-- Prove2me | Theorems.hex_f2.hex_9d.Thm_TunnellN41_exec_residual_apply
-- name    : TunnellN41.exec_residual_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:12:07.314982+00:00
-- url     : https://prove2.me/theorems/f29d9406-7bbc-5cd0-b1e3-bed5b5840321
-- title:
--   Tunnell N41: exec residual apply
-- statement:
--   On a residual odd source the assembled map is the residual branch.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L133-L151
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L133-L151

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41

theorem TunnellN41.exec_residual_apply {n : ℤ} (hnpos : 0 < n) (hsq : Squarefree n)
    (fb : TunnellMap.AResidual n) (s : TunnellMap.BResidual n) (q : TunnellMap.BRep n)
    (hq : q.1 = s.1.1) :
    TunnellMap.paperTunnellMapExec hnpos hsq fb q =
      (TunnellMap.RecordDA.residualMapExec hnpos hsq fb s).1 := by sorry
