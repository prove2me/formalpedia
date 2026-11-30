-- Prove2me | Theorems.hex_f2.hex_3d.Thm_Freiman_section14_s0012_plan0006_specs_0000_0014
-- name    : Freiman.section14_s0012_plan0006_specs_0000_0014
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T04:02:30.54698+00:00
-- url     : https://prove2.me/theorems/f23dde87-60ea-42f1-8754-8ee008c647de
-- title:
--   Freiman.section14_s0012_plan0006_specs_0000_0014
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ (((section14State section14Catalog 12).plans[6]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 14, section14SpecValid section14Catalog (section14State section14Catalog 12) ((section14State section14Catalog 12).plans[6]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0012_plan0006_specs_0000_0014 : ∀ gs ∈ (((section14State section14Catalog 12).plans[6]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 0).take 14, section14SpecValid section14Catalog (section14State section14Catalog 12) ((section14State section14Catalog 12).plans[6]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
