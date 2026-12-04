-- Prove2me | Theorems.hex_dd.hex_96.Thm_Gp91_GlobalTheory_CapelliSmooth_entry_conj
-- name    : Gp91.GlobalTheory.CapelliSmooth.entry_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:50:03.957727+00:00
-- url     : https://prove2.me/theorems/dd9691a2-1667-5e9c-9999-00c051a271fc
-- title:
--   Capelli Smooth: entry conj
-- statement:
--   The Capelli Smooth construction uses the entry conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/QuantumDeterminantEigenvalue.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/QuantumDeterminantEigenvalue.lean#L25-L31

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_e3.hex_1b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnCovDet
import Definitions.hex_d5.hex_8b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnCovLin
import Definitions.hex_f7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FreeAlgebraActionCapelliDeterminantEqOperatorStatement
import Definitions.hex_5c.hex_85.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DerivedActionExpandMatrixUnitsStatement
import Definitions.hex_16.hex_e6.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_SmoothVectorsDiscreteSeriesGlModuleStatement
import Definitions.hex_87.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothVectorsComplexDerivedActionCayleyTransportStatement
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_dc.hex_67.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_QuantumDeterminantEigenvalue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.GlobalTheory Gp91.GlobalTheory.CapelliSmooth

theorem Gp91.GlobalTheory.CapelliSmooth.entry_conj {n : ℕ} (P P' : Matrix (Fin n) (Fin n) ℂ) (a b c d : Fin n) :
    (P * Matrix.single a b (1 : ℂ) * P') c d = P c a * P' b d := by sorry
