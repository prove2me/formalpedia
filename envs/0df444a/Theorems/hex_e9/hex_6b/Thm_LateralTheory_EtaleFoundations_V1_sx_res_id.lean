-- Prove2me | Theorems.hex_e9.hex_6b.Thm_LateralTheory_EtaleFoundations_V1_sx_res_id
-- name    : LateralTheory.EtaleFoundations.V1.sx_res_id
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:29:52.408996+00:00
-- url     : https://prove2.me/theorems/e96b8f30-f329-52e3-9463-2ea3dbb8fd6a
-- title:
--   V1: sx res id
-- statement:
--   The V1 construction uses the sx res id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsNaturalEtaleKummerDegreeOneValueOfRootsKum.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsNaturalEtaleKummerDegreeOneValueOfRootsKum.lean#L43-L44

import Definitions.hex_2a.hex_fd.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleKummerChernClassCochainOfDegreeValues
import Definitions.hex_44.hex_8c.Def_Development_EtaleCohomology_TateTwists_EtalePrimitiveRootsExistLocally
import Definitions.hex_b7.hex_62.Def_Development_EtaleCohomology_TateTwists_EtaleKummerTriangleExists
import Definitions.hex_50.hex_04.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsSeparatedAndGlue
import Definitions.hex_76.hex_8e.Def_Development_EtaleCohomology_TateTwists_ExistsNaturalEtaleKummerDegreeOneValueOfRootsKum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.V1

theorem LateralTheory.EtaleFoundations.V1.sx_res_id {E : Spc} {p : ℕ} {U : Scheme.{0}} (x : Sx E p U) : x.res (𝟙 U) = x := by sorry
