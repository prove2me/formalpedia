-- Prove2me | Theorems.hex_fd.hex_7c.Thm_UpperTheory_Gal_crystallineComparison_Mod_esNorm_of
-- name    : UpperTheory.Gal.crystallineComparison.Mod.esNorm_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T08:53:40.527354+00:00
-- url     : https://prove2.me/theorems/fd7c1fe9-c5a3-5c56-b6e7-e1be4f31df69
-- title:
--   Mod: es Norm of
-- statement:
--   The Mod construction uses the es Norm of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/MEsNorm.lean#L16-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/MEsNorm.lean#L16-L43

import Definitions.hex_65.hex_b1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_FrobKill
import Definitions.hex_ff.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassifyingMapSymplecticLevelEquivariant
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectPullbackBis
import Definitions.hex_c3.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarQuotientStatement
import Definitions.hex_ad.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagModelValueIndependent
import Definitions.hex_4f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPotentialBlockDecomposition
import Definitions.hex_b9.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePartialBlockMap
import Definitions.hex_a4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagBundleMetricLine
import Definitions.hex_f0.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedNormalModelGenericCorrespondence
import Definitions.hex_e5.hex_14.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteFlatCoverModelIntegral
import Definitions.hex_4b.hex_31.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_MEsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES

theorem UpperTheory.Gal.crystallineComparison.Mod.esNorm_of (hG : UpperTheory.Gal.crystallineComparison.Mod.EsGen) : UpperTheory.Gal.crystallineComparison.Mod.EsNorm := by sorry
