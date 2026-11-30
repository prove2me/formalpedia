-- Prove2me | Definitions.hex_34.hex_12.Def_Cryptography_CatalogbuildSharedSpbhypComm_SpbHyp_comm
-- name    : Cryptography_CatalogbuildSharedSpbhypComm_SpbHyp_comm
-- status  : Definition
-- author  : @raver1975
-- created : 2026-09-12T02:12:09.368952+00:00
-- url     : https://prove2.me/theorems/3412c2af-a87b-4561-a139-0018da69a9bd
-- title:
--   Aether Catalog definitions — Cryptography_CatalogbuildSharedSpbhypComm_SpbHyp_comm
-- statement:
--   Definition bundle for the Aether Catalog module `Cryptography.CatalogbuildSharedSpbhypComm.SpbHyp.comm`, transplanted by skeleton subtraction; supplies the types and constants the catalog's theorems import.

-- Def bundle generated from Cryptography/CatalogbuildSharedSpbhypComm/SpbHyp_comm.lean by skeleton subtraction
import Mathlib

/-! # CatalogBuild.Shared.SpbHyp_comm

Auto-generated from theorem catalog database.
Domain: EML
Declarations: 6
-/

noncomputable section

/-- The hyperbolic SPB (Einstein velocity addition). -/
def spbHyp (x y : ℝ) : ℝ := (x + y) / (1 + x * y)






end


