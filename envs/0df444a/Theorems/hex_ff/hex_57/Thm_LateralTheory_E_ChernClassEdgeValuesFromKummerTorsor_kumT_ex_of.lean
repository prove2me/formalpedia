-- Prove2me | Theorems.hex_ff.hex_57.Thm_LateralTheory_E_ChernClassEdgeValuesFromKummerTorsor_kumT_ex_of
-- name    : LateralTheory.E.ChernClassEdgeValuesFromKummerTorsor.kumT_ex_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:22.800325+00:00
-- url     : https://prove2.me/theorems/ff575617-d88e-5338-a1ed-17294e9ce21b
-- title:
--   Chern Class Edge Values From Kummer Torsor: kum T ex of
-- statement:
--   The Chern Class Edge Values From Kummer Torsor construction uses the kum T ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassValueFirst.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassValueFirst.lean#L12-L15

import Definitions.hex_ed.hex_d5.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassExistence
import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_76.hex_8e.Def_Development_EtaleCohomology_TateTwists_ExistsNaturalEtaleKummerDegreeOneValueOfRootsKum
import Definitions.hex_8d.hex_26.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertibleOrder
import Definitions.hex_d3.hex_d1.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsGlueOfForgetIsSheaf
import Definitions.hex_5f.hex_07.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassValueFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernClassEdgeValuesFromKummerTorsor

theorem LateralTheory.E.ChernClassEdgeValuesFromKummerTorsor.kumT_ex_of (hk : LateralTheory.E.CupProductRingLaws.LeafKumTExists) : LateralTheory.EtaleFoundations.EtaleKummerTriangleExists := by sorry
