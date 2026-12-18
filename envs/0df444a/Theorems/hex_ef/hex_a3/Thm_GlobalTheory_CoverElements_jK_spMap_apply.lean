-- Prove2me | Theorems.hex_ef.hex_a3.Thm_GlobalTheory_CoverElements_jK_spMap_apply
-- name    : GlobalTheory.CoverElements.jK_spMap_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:58:47.902674+00:00
-- url     : https://prove2.me/theorems/efa3f08f-7a6f-5dea-a6b9-6fff82eb1852
-- title:
--   Cover Elements: j K sp Map apply
-- statement:
--   The Cover Elements construction uses the j K sp Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStalkElementsApproxLeadingTermQuotients.lean#L180-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStalkElementsApproxLeadingTermQuotients.lean#L180-L187

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_3e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdlAlongComapEq
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_2b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldMapFiniteOfQuasiFinite
import Definitions.hex_25.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyClosureExtensionAbelianScheme
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinePolarisedMonomialPeriodsMonomialData
import Definitions.hex_13.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkIdPow
import Definitions.hex_80.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqLeOfForallNonneg
import Definitions.hex_72.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitExistsAfterFiniteExtensionOfCompleteDVRStatement
import Definitions.hex_48.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproximateSeriesLeadingTermFourierSystemStatement
import Definitions.hex_69.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCorrectionApproximateIdealSectionsStatement
import Definitions.hex_cb.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisationNormalisedBlowupSiegelModelStatement
import Definitions.hex_9b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlowupChartIdealSheafEqSpanMonomialStatement
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkElementsApproxLeadingTermQuotients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CoverElements

theorem GlobalTheory.CoverElements.jK_spMap_apply {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] (ρ : A →+* B)
    (hρ : Function.Injective ρ) (w : Sp (FractionRing B)) : (jK B ≫ spMap ρ) w = (⊥ : PrimeSpectrum A) := by sorry
