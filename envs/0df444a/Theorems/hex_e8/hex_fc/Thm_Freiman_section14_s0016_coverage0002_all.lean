-- Prove2me | Theorems.hex_e8.hex_fc.Thm_Freiman_section14_s0016_coverage0002_all
-- name    : Freiman.section14_s0016_coverage0002_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T00:50:51.587685+00:00
-- url     : https://prove2.me/theorems/e8fc9dba-e747-4fc1-8b04-87be3f872abd
-- title:
--   Freiman.section14_s0016_coverage0002_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ pl ∈ ((section14State section14Catalog 16).plans.drop 2).take 1, ∀ b ∈ section14Parents section14Catalog (section14State section14Catalog 16), section14Recorded section14Catalog 16 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 16 b.branch gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0016_coverage0002_all : ∀ pl ∈ ((section14State section14Catalog 16).plans.drop 2).take 1, ∀ b ∈ section14Parents section14Catalog (section14State section14Catalog 16), section14Recorded section14Catalog 16 b.branch pl.excludedGoal (-1) ∨ ∀ gs ∈ pl.specs, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 16 b.branch gs.1 j := by sorry
