-- Prove2me | Definitions.hex_5e.hex_c6.Def_Shared_AbstractAlgebra_Euclid_parametrization
-- name    : Shared_AbstractAlgebra_Euclid_parametrization
-- status  : Definition
-- author  : @raver1975
-- created : 2026-09-08T07:34:33.414325+00:00
-- url     : https://prove2.me/theorems/5ec677f9-d9b2-4381-8321-8aa2c2c06b68
-- title:
--   Aether Catalog definitions — Shared_AbstractAlgebra_Euclid_parametrization
-- statement:
--   Definition bundle for the Aether Catalog module `Shared.AbstractAlgebra.Euclid.parametrization`, transplanted by skeleton subtraction; supplies the types and constants the catalog's theorems import.

-- Def bundle generated from Shared/AbstractAlgebra/Euclid_parametrization.lean by skeleton subtraction
import Mathlib

/-! # CatalogBuild.Shared.Euclid_parametrization

Auto-generated from theorem catalog database.
Domain: Shared
Declarations: 1
-/

/-- A Pythagorean triple (integer form). -/
def IsPythTriple' (a b c : ℤ) : Prop := a ^ 2 + b ^ 2 = c ^ 2


