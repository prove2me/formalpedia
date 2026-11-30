-- Prove2me | Theorems.hex_f1.hex_96.Thm_Freiman_section14_s0008_plan0004_specs_0016_0032
-- name    : Freiman.section14_s0008_plan0004_specs_0016_0032
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T06:20:43.457107+00:00
-- url     : https://prove2.me/theorems/f1965e1a-c86f-447b-b38d-4313c035deab
-- title:
--   Freiman.section14_s0008_plan0004_specs_0016_0032
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 8).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 16).take 16, section14SpecValid section14Catalog (section14State section14Catalog 8) ((section14State section14Catalog 8).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0008_plan0004_specs_0016_0032 : ∀ gs ∈ (((section14State section14Catalog 8).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 16).take 16, section14SpecValid section14Catalog (section14State section14Catalog 8) ((section14State section14Catalog 8).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
