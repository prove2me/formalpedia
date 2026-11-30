-- Prove2me | Definitions.hex_44.hex_ab.Def_Kourovka_Modules_FiniteModuleGenerators
-- name    : Kourovka_Modules_FiniteModuleGenerators
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T07:46:09.43903+00:00
-- url     : https://prove2.me/theorems/44ab7c80-56fb-4e3e-962b-f8ab77ba7b30
-- title:
--   Finite Module Generators
-- statement:
--   Definitions and structural lemmas for Finite Module Generators, from Achyuth Jayadevan's pinned Effective enumeration of metabelian presentations development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Achxy/k-17-124/blob/16624b89b2bb8c8c61f023bd153c6c60707720f3/Kourovka/Modules/FiniteModuleGenerators.lean

import Definitions.hex_13.hex_a0.Def_Kourovka_Modules_ModuleRealization
set_option autoImplicit true
noncomputable section
set_option maxHeartbeats 50000
namespace Kourovka.MetabelianEnumeration.CofinalCover
open FiniteCover ValuationModule
end Kourovka.MetabelianEnumeration.CofinalCover


