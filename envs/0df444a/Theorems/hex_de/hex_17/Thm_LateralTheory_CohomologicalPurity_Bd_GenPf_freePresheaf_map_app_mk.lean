-- Prove2me | Theorems.hex_de.hex_17.Thm_LateralTheory_CohomologicalPurity_Bd_GenPf_freePresheaf_map_app_mk
-- name    : LateralTheory.CohomologicalPurity.Bd.GenPf.freePresheaf_map_app_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:48:49.469356+00:00
-- url     : https://prove2.me/theorems/de17e4e8-7a92-5513-a6f0-9e40d9fa894c
-- title:
--   Gen Pf: free Presheaf map app mk
-- statement:
--   The Gen Pf construction uses the free Presheaf map app mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/FreePMapMk.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/FreePMapMk.lean#L20-L23

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_74.hex_2b.Def_Development_EtaleCohomology_CohomologicalPurity_FreePMapMk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd
open LateralTheory.CohomologicalPurity.Bd.GenPf
variable (R : Type) [CommRing R]

theorem LateralTheory.CohomologicalPurity.Bd.GenPf.freePresheaf_map_app_mk {P P' : PSh} (f : P ⟶ P') (U : Scheme.{0}) (x : P.obj (op U)) :
    (((freeP R).map f).app (op U)).hom (mk R x) = mk R (f.app (op U) x) := by sorry
