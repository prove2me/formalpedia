-- Prove2me | Theorems.hex_dd.hex_f1.Thm_GlobalTheory_GapAmpUniform_amplitude_bounds_uniform_gap
-- name    : GlobalTheory.GapAmpUniform.amplitude_bounds_uniform_gap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:07:40.618493+00:00
-- url     : https://prove2.me/theorems/ddf13493-1876-59a5-9b7b-8fde70ae866e
-- title:
--   Gap Amp Uniform: amplitude bounds uniform gap
-- statement:
--   The Gap Amp Uniform construction uses the amplitude bounds uniform gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeBoundsUniformLargeGapFamilies.lean#L33-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeBoundsUniformLargeGapFamilies.lean#L33-L54

import Mathlib
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_c2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmpBoundsUniformOfInputs
import Definitions.hex_a0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UniformAmplitudeBoundWideRangeLargeGapStatement
import Definitions.hex_e2.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsAllAlongFamilyGap
import Definitions.hex_19.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DegIAlongFamily
import Definitions.hex_55.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PtDlAlongFamilyGap
import Definitions.hex_2f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TcritLowAlongFamilyGap
import Definitions.hex_e9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeNormDegreeAlongFamilyOfKFiniteIdentity
import Definitions.hex_fc.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SchurAlongFamily
import Definitions.hex_03.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdSubEqProdFactorial
import Definitions.hex_4f.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsWordLetters
import Definitions.hex_52.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeBoundsUniformLargeGapFamilies
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open GlobalTheory GlobalTheory.GapAmpUniform

theorem GlobalTheory.GapAmpUniform.amplitude_bounds_uniform_gap : Formalism.HermitianLatticesTheory.SiegelMassRatio → GlobalTheory.GapIn.Hyp → BpJoin.ThmBpDS → ∀ Cg cb Cu cT CT C0 A C1 : ℝ, ∃ C C2 Ch thr : ℝ, 0 ≤ C ∧ 0 ≤ Ch ∧ ∀ (eps : ℝ) (Fm : FamP eps), thr ≤ sC' Fm → thr ≤ sCl Fm → PX.RanksF Fm C0 Cg cb Cu cT CT → ∀ Cpr : ℝ, ∀ δ > 0, (OwnEv Fm fun C' Cl x i => VanishingOnXAndXPlus.AmplitudeBoundsConjunction (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 A C1 Cpr C C2 Ch δ) := by sorry
