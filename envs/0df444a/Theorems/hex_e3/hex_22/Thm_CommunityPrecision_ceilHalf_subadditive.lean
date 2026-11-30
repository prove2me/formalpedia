-- Prove2me | Theorems.hex_e3.hex_22.Thm_CommunityPrecision_ceilHalf_subadditive
-- name    : CommunityPrecision.ceilHalf_subadditive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T08:44:11.538362+00:00
-- url     : https://prove2.me/theorems/e322b5cd-0479-48cc-8fef-3f68dcb68cb4
-- title:
--   CommunityPrecisionProfile: Ceil Half subadditive
-- statement:
--   Precision accounting for arbitrary finite profiles of Gaussian-integer operations.
--
--   [Original Lean source](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/gaussian-parity-synthesis/CommunityPrecisionProfile.lean#L13-L16). Imported from CrocSwap/integer-mult-bounds at `7c49fe32c55d`. Original work by Alejandro Zarzuelo Urdiales, with the assistance and predecessor credits recorded in the source provenance. [Attribution notice](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/NOTICE). Apache-2.0. Imported by marwahaha using lean-splitter.
-- source:
--   https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/gaussian-parity-synthesis/CommunityPrecisionProfile.lean#L13-L16 | Apache-2.0 | CrocSwap contributors; see pinned NOTICE | lean-splitter import, independently validated on Hetzner

import Std
import Definitions.hex_93.hex_9c.Def_CommunityPrecisionProfile
set_option autoImplicit true
open CommunityPrecision

theorem CommunityPrecision.ceilHalf_subadditive (a b : Nat) :
    ceilHalf (a+b) ≤ ceilHalf a + ceilHalf b := by sorry
