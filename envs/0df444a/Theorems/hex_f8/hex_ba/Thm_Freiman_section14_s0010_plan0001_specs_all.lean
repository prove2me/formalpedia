-- Prove2me | Theorems.hex_f8.hex_ba.Thm_Freiman_section14_s0010_plan0001_specs_all
-- name    : Freiman.section14_s0010_plan0001_specs_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T18:11:20.135986+00:00
-- url     : https://prove2.me/theorems/f8ba6515-dc1f-4f22-8ad7-167779f7f9a8
-- title:
--   Freiman.section14_s0010_plan0001_specs_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ ((section14State section14Catalog 10).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 10) ((section14State section14Catalog 10).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0010_plan0001_specs_all : ∀ gs ∈ ((section14State section14Catalog 10).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 10) ((section14State section14Catalog 10).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
