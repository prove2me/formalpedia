-- Prove2me | Theorems.hex_eb.hex_16.Thm_Freiman_section14_s0014_plan0004_specs_all
-- name    : Freiman.section14_s0014_plan0004_specs_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T03:07:36.715976+00:00
-- url     : https://prove2.me/theorems/eb16bf68-8b31-4e13-9083-c75a4ab60dd3
-- title:
--   Freiman.section14_s0014_plan0004_specs_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. ∀ gs ∈ ((section14State section14Catalog 14).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 14) ((section14State section14Catalog 14).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0014_plan0004_specs_all : ∀ gs ∈ ((section14State section14Catalog 14).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 14) ((section14State section14Catalog 14).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
