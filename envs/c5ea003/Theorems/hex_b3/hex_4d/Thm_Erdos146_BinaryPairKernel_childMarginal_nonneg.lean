-- Prove2me | Theorems.hex_b3.hex_4d.Thm_Erdos146_BinaryPairKernel_childMarginal_nonneg
-- name    : Erdos146.BinaryPairKernel.childMarginal_nonneg
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-08-04T04:40:31.937348+00:00
-- url     : https://prove2.me/theorems/b34d272f-a2f4-4d42-9dfc-75d5a2251802
-- title:
--   The child marginal is nonnegative
-- statement:
--   Supporting fact for the two-bit pair kernel of Section 5, which governs how much conditional entropy a child bit can carry given its two parent bits. The child marginal is a probability: it is nonnegative.
-- source:
--   https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L9994-L10005

import Definitions.hex_6d.hex_17.Def_erdos146_core2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

open Erdos146
open Erdos146.BinaryPairKernel
open Filter Finset SimpleGraph
open scoped Topology

theorem Erdos146.BinaryPairKernel.childMarginal_nonneg (kernel : BinaryPairKernel) :
    0 ≤ kernel.childMarginal := by sorry
