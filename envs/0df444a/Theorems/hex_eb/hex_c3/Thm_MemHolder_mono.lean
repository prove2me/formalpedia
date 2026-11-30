-- Prove2me | Theorems.hex_eb.hex_c3.Thm_MemHolder_mono
-- name    : MemHolder.mono
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:09:00.408168+00:00
-- url     : https://prove2.me/theorems/ebc383a9-dbf8-5ab3-8558-1b26cb476627
-- title:
--   Mem Holder: mono
-- statement:
--   The source theorem `MemHolder.mono` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Topology.lean#L53-L68

import Mathlib.Topology.MetricSpace.HolderNorm



open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

theorem MemHolder.mono {X Y : Type*} [PseudoMetricSpace X] [hX : BoundedSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} {r s : ℝ≥0} (hf : MemHolder r f) (hs : s ≤ r) :
    MemHolder s f := by sorry
