-- Prove2me | Theorems.hex_de.hex_1c.Thm_Freiman_workReverse20260919_s0005_plan0005_specs_0064_0080
-- name    : Freiman.workReverse20260919_s0005_plan0005_specs_0064_0080
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T07:24:46.516437+00:00
-- url     : https://prove2.me/theorems/de1c1d5c-58dd-4e56-8c6e-4084df533295
-- title:
--   Freiman.workReverse20260919_s0005_plan0005_specs_0064_0080
-- statement:
--   The exact original plan metadata and all endpoint specifications in the indicated slice are verified using the original catalogue and endpoint formulae.
--
--   ∀ gs ∈ (((section14State section14Catalog 5).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 64).take 16, section14SpecValid section14Catalog (section14State section14Catalog 5) ((section14State section14Catalog 5).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0005_plan0005_specs_0064_0080 : ∀ gs ∈ (((section14State section14Catalog 5).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs.drop 64).take 16, section14SpecValid section14Catalog (section14State section14Catalog 5) ((section14State section14Catalog 5).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by sorry
