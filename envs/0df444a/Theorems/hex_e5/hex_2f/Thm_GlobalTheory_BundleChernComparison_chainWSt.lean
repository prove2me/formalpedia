-- Prove2me | Theorems.hex_e5.hex_2f.Thm_GlobalTheory_BundleChernComparison_chainWSt
-- name    : GlobalTheory.BundleChernComparison.chainWSt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T13:10:54.592494+00:00
-- url     : https://prove2.me/theorems/e52f13cb-1c5f-5e43-a012-96f0e6a25025
-- title:
--   Bundle Chern Comparison: chain WSt
-- statement:
--   The Bundle Chern Comparison construction uses the chain WSt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainStatementOfPublishedInputs.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainStatementOfPublishedInputs.lean#L42-L50

import Mathlib
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_96.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasChainW
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_e2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantChainPointsHypStatement
import Definitions.hex_21.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupStructureOfPublishedInputsStatement
import Definitions.hex_8b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOpnOfSpecializes
import Definitions.hex_a1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainPointsReadLieStatement
import Definitions.hex_d5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainPointsOmegaStableStatement
import Definitions.hex_af.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainPtsWStOfEqChainSt
import Definitions.hex_dd.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainStatementOfPublishedInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.ChainPts
open GlobalTheory GlobalTheory.BundleChernComparison

theorem GlobalTheory.BundleChernComparison.chainWSt : GlobalTheory.CovTop.HypothesesXH → GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → GlobalTheory.Published.RegularAlteration →
    GlobalTheory.Published.ScholzeWeinsteinB → GlobalTheory.Published.PrismaticDieudonnePerfd → ChainWSt := by sorry
