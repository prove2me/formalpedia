-- Prove2me | Theorems.hex_f6.hex_11.Thm_GlobalTheory_PowGerm_pointStatements_on_copies
-- name    : GlobalTheory.PowGerm.pointStatements_on_copies
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:52:30.874906+00:00
-- url     : https://prove2.me/theorems/f6119240-af03-5f4a-8776-ea5ae2182cde
-- title:
--   Pow Germ: point Statements on copies
-- statement:
--   The Pow Germ construction uses the point Statements on copies property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PointStatementsOnCopiesHold.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PointStatementsOnCopiesHold.lean#L24-L33

import Mathlib
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_8c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JetsOnCopiesOfCompatibleFrames
import Definitions.hex_11.hex_83.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsUnitOfPrimeNe
import Definitions.hex_33.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GermOfFamHolds
import Definitions.hex_fd.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowPELOfLaws
import Definitions.hex_21.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTermLe
import Definitions.hex_8f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImportsTer
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_69.hex_24.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointStatementsOnCopiesHold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open IsDedekindDomain
open GlobalTheory GlobalTheory.PowGerm

theorem GlobalTheory.PowGerm.pointStatements_on_copies :
    RPointT ∧ GenPointT ∧ JetsOnCopiesCompatibleFrames ∧ GermOfFamT ∧ ThetaFrameF ∧ PowPELF := by sorry
