-- Prove2me | Theorems.hex_fb.hex_ef.Thm_GlobalTheory_QuotDiscrete_isInvInvariant_of_isMulRightInvariant
-- name    : GlobalTheory.QuotDiscrete.isInvInvariant_of_isMulRightInvariant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:20:58.550105+00:00
-- url     : https://prove2.me/theorems/fbef81c9-908a-53fa-9d23-4d04540c3c53
-- title:
--   Quot Discrete: is Inv Invariant of is Mul Right Invariant
-- statement:
--   The Quot Discrete construction uses the is Inv Invariant of is Mul Right Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/QuotientIntegrationFormulaDiscreteSubgroupLeft.lean#L13-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/QuotientIntegrationFormulaDiscreteSubgroupLeft.lean#L13-L41

import Mathlib
import Definitions.hex_1f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InvariantRadonFibre
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre
open scoped ENNReal
open GlobalTheory GlobalTheory.QuotDiscrete
open MeasureTheory
open scoped ENNReal

theorem GlobalTheory.QuotDiscrete.isInvInvariant_of_isMulRightInvariant {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] : μ.IsInvInvariant := by sorry
