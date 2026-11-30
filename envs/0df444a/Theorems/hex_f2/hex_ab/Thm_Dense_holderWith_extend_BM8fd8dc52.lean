-- Prove2me | Theorems.hex_f2.hex_ab.Thm_Dense_holderWith_extend_BM8fd8dc52
-- name    : Dense.holderWith_extend_BM8fd8dc52
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:15:06.222386+00:00
-- url     : https://prove2.me/theorems/f2abac65-641b-4a1b-b36d-f4b682352609
-- title:
--   Dense: holder With extend
-- statement:
--   The source theorem `Dense.holderWith_extend` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Topology.lean#L22-L39

import Mathlib.Topology.MetricSpace.HolderNorm



open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

theorem Dense.holderWith_extend_BM8fd8dc52 (hs : Dense s) (hf : HolderWith C r f) (hr : 0 < r) :
    HolderWith C r (hs.extend f) := by sorry
