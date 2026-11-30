-- Prove2me | Theorems.hex_f2.hex_29.Thm_GlobalTheory_RankOneExact_herm_last
-- name    : GlobalTheory.RankOneExact.herm_last
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:23:04.250053+00:00
-- url     : https://prove2.me/theorems/f229b746-44f6-4ac0-9bb0-a337002b4a6d
-- title:
--   Rank One Exact: herm last
-- statement:
--   The Rank One Exact construction uses the herm last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RankOneUnitaryIntegrationFormulaExactConstant.lean#L492-L513
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RankOneUnitaryIntegrationFormulaExactConstant.lean#L492-L513

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_e2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsHaarOnIffGroupsUnitaryUnipotent
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_d9.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFrameConjUnitaryBlockEqUnitaryComplement
import Definitions.hex_49.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarVolumeThinTubeUnitaryProductAsymptoticStatement
import Definitions.hex_5b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDensityAtIdentityUnitaryGroupProbabilityStatement
import Definitions.hex_a0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RankOneUnitaryIntegrationFormulaExactConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.RankOneExact
open Formalism.FourierDecayAlt.B2 (embWb UWb zWeight)
open Formalism.FourierDecayAlt.P.RankOneEmbeddings.Wb
variable {k r : ℕ}

theorem GlobalTheory.RankOneExact.herm_last (m : Mat k r) (a b : ℝ) :
    herm (Hpk k r) (m *ᵥ ((a : ℂ) • bvec (wI k r (Fin.last k)))) ((b : ℂ) • bvec (wI k r (Fin.last k))) =
      -((a * b : ℝ) : ℂ) * m (wI k r (Fin.last k)) (wI k r (Fin.last k)) := by sorry
