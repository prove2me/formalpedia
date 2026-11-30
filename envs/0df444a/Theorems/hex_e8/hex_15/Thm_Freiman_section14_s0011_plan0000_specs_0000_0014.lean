-- Prove2me | Theorems.hex_e8.hex_15.Thm_Freiman_section14_s0011_plan0000_specs_0000_0014
-- name    : Freiman.section14_s0011_plan0000_specs_0000_0014
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T09:47:11.492971+00:00
-- url     : https://prove2.me/theorems/e815a761-2da6-4a69-a3f5-c3769a883bce
-- title:
--   Freiman.section14_s0011_plan0000_specs_0000_0014
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 11).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 14, section14SpecValid section14Catalog (section14State section14Catalog 11) ((section14State section14Catalog 11).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0011_plan0000_specs_0000_0014 : ∀ gs ∈ (((section14State section14Catalog 11).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 14, section14SpecValid section14Catalog (section14State section14Catalog 11) ((section14State section14Catalog 11).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
