-- Prove2me | Theorems.hex_e8.hex_d6.Thm_Freiman_section14_s0007_coverage0005_parentidx0010_specs_0024_0032
-- name    : Freiman.section14_s0007_coverage0005_parentidx0010_specs_0024_0032
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T10:09:33.173152+00:00
-- url     : https://prove2.me/theorems/e8d60192-4877-4c87-a5a7-e383209b6dfb
-- title:
--   Freiman.section14_s0007_coverage0005_parentidx0010_specs_0024_0032
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 7).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 24).take 8, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 7 10 gs.1 j
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0007_coverage0005_parentidx0010_specs_0024_0032 : ∀ gs ∈ (((section14State section14Catalog 7).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 24).take 8, ∀ j ∈ List.range (section14GoalBranches section14Catalog (section14Goal section14Catalog gs.1)).length, (section14Branch section14Catalog (section14Goal section14Catalog gs.1) j).2 = .automatic ∨ section14Recorded section14Catalog 7 10 gs.1 j := by sorry
