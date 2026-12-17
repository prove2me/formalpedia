-- Prove2me | Theorems.hex_ec.hex_49.Thm_GlobalTheory_CovGminTop_covering_min_genus_bound
-- name    : GlobalTheory.CovGminTop.covering_min_genus_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:17:03.580704+00:00
-- url     : https://prove2.me/theorems/ec49199d-4fd1-5cd8-b383-33d05ff1b6bb
-- title:
--   Cov Gmin Top: covering min genus bound
-- statement:
--   The Cov Gmin Top construction uses the covering min genus bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/HodgeBundleWeights/CoveringMinGenusBound.lean#L24-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/HodgeBundleWeights/CoveringMinGenusBound.lean#L24-L47

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinimalGenusBound
import Definitions.hex_a2.hex_09.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ToKnownTheoremsOf
import Definitions.hex_01.hex_c6.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ExistsGoodCoverAtMinimalLevel
import Definitions.hex_ee.hex_a3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_DeepLatticeEqLevelLatticeOfCovers
import Definitions.hex_56.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinimalGenusBoundStatement
import Definitions.hex_39.hex_e4.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_CoveringMinGenusBound
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.AllWt GlobalTheory.LevDesc
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory GlobalTheory.CovGminTop

theorem GlobalTheory.CovGminTop.covering_min_genus_bound : _root_.GlobalTheory.CovTop.PublishedHodgeBundleTheorems → Gram → DeepGood → Size → Gmin := by sorry
