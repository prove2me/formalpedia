-- Prove2me | Theorems.hex_f1.hex_93.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_Glue_cube_pairs_diag
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.Glue.cube_pairs_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:55:40.173133+00:00
-- url     : https://prove2.me/theorems/f1931037-5243-552b-8c37-24f7f1e831d1
-- title:
--   Glue: cube pairs diag
-- statement:
--   The Glue construction uses the cube pairs diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCoboundaryOfPairsCocycle.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCoboundaryOfPairsCocycle.lean#L24-L34

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
import Definitions.hex_8c.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulEqZeroOfMem
import Definitions.hex_34.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomogeneousFamilySaturating
import Definitions.hex_c4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexGradedModuleExactAtOfLargeDegree
import Definitions.hex_da.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsGradedMapGlueD
import Definitions.hex_df.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CechHOneVanishesOnOpenOfIsAffineOpen
import Definitions.hex_cd.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCoboundaryOfPairsCocycle
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_f5.hex_4e.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_triple_ij
import Theorems.hex_e0.hex_39.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_triple_ik
import Theorems.hex_1e.hex_31.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_triple_jk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
open GlobalTheory.CompanionTheory.FormalAlg.Lift.Glue
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift GlobalTheory.CompanionTheory.FormalAlg.Lift.Glue

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.Glue.cube_pairs_diag {ι : Type} [LinearOrder ι] {A : Type} [CommRing A] (C : Cube.{0} ι A)
    (c : ∀ i j : ι, C.obj {i, j})
    (hc : ∀ i j k, Cube.res C (sub_triple_ij i j k) (c i j) +
      Cube.res C (sub_triple_jk i j k) (c j k) = Cube.res C (sub_triple_ik i j k) (c i k))
    (i : ι) : c i i = 0 := by sorry
