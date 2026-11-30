-- Prove2me | Theorems.hex_f6.hex_cf.Thm_CommunityPrecision_arbitrary_profile_bound
-- name    : CommunityPrecision.arbitrary_profile_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T08:44:11.538362+00:00
-- url     : https://prove2.me/theorems/f6cf265d-aef8-42cb-8a1c-7b0b07dc15e3
-- title:
--   CommunityPrecisionProfile: Arbitrary profile bound
-- statement:
--   Precision accounting for arbitrary finite profiles of Gaussian-integer operations.
--
--   [Original Lean source](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/gaussian-parity-synthesis/CommunityPrecisionProfile.lean#L45-L54). Imported from CrocSwap/integer-mult-bounds at `7c49fe32c55d`. Original work by Alejandro Zarzuelo Urdiales, with the assistance and predecessor credits recorded in the source provenance. [Attribution notice](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/NOTICE). Apache-2.0. Imported by marwahaha using lean-splitter.
-- source:
--   https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/gaussian-parity-synthesis/CommunityPrecisionProfile.lean#L45-L54 | Apache-2.0 | CrocSwap contributors; see pinned NOTICE | lean-splitter import, independently validated on Hetzner

import Std
import Definitions.hex_93.hex_9c.Def_CommunityPrecisionProfile
set_option autoImplicit true
open CommunityPrecision

theorem CommunityPrecision.arbitrary_profile_bound (xs : List (Nat × Nat)) (f : Nat) :
    precisionCharge xs f ≤ precisionCharge xs 1 * f := by sorry
