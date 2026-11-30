-- Prove2me | Theorems.hex_f4.hex_9b.Thm_LateralTheory_EtaleFoundations_V1_sx_res_comp
-- name    : LateralTheory.EtaleFoundations.V1.sx_res_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:29:48.235133+00:00
-- url     : https://prove2.me/theorems/f49bcacb-2810-5d02-981b-9e58cb4e9d35
-- title:
--   V1: sx res comp
-- statement:
--   The V1 construction uses the sx res comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsNaturalEtaleKummerDegreeOneValueOfRootsKum.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsNaturalEtaleKummerDegreeOneValueOfRootsKum.lean#L39-L41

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

theorem LateralTheory.EtaleFoundations.V1.sx_res_comp {E : Spc} {p : ℕ} {W V U : Scheme.{0}} (k : W ⟶ V) (g : V ⟶ U) (x : Sx E p U) :
    (x.res g).res k = x.res (k ≫ g) := by sorry
