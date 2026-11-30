-- Prove2me | Theorems.hex_f2.hex_09.Thm_Freiman_section14_s0011_plan0003_specs_all
-- name    : Freiman.section14_s0011_plan0003_specs_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T16:10:33.994807+00:00
-- url     : https://prove2.me/theorems/f2094dd7-846b-411e-b19b-78025504bd9f
-- title:
--   Freiman.section14_s0011_plan0003_specs_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ ((section14State section14Catalog 11).plans[3]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 11) ((section14State section14Catalog 11).plans[3]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0011_plan0003_specs_all : ∀ gs ∈ ((section14State section14Catalog 11).plans[3]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 11) ((section14State section14Catalog 11).plans[3]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
