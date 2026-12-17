-- Prove2me | Theorems.hex_fa.hex_3a.Thm_GlobalTheory_LevelPrimeUpper_levelPrime_le_at_points
-- name    : GlobalTheory.LevelPrimeUpper.levelPrime_le_at_points
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:47:08.054706+00:00
-- url     : https://prove2.me/theorems/fa3ab06f-fb3a-5d6c-945f-41fde7ea0181
-- title:
--   Level Prime Upper: level Prime le at points
-- statement:
--   The Level Prime Upper construction uses the level Prime le at points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TraceUpperBoundAllMembers.lean#L406-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TraceUpperBoundAllMembers.lean#L406-L410

import Mathlib
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PtRows
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_9a.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_VanishingGramTermsBoundParams
import Definitions.hex_8a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdmissibleRanksAllMembers
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowNumAt
import Definitions.hex_8d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EventuallyConstructedPointHostSizeNumerical
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_7c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BinaryHermitianFormRepresentsTotallyPositive
import Definitions.hex_2f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FdegHCRowsMulSuperfactorialLeVandermondeStatement
import Definitions.hex_e9.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CloudAddNodeLeTenBaseSizeStatement
import Definitions.hex_d5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TraceUpperBoundAllMembers
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevelPrimeUpper
open Formalism.MainNotions.StandardLattice Finset

theorem GlobalTheory.LevelPrimeUpper.levelPrime_le_at_points : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (p : Bl.Prm hL),
    GlobalTheory.Fc.RowE (Bl.IsGoodE p.s) (Bl.IsLinked p)
      (fun κ D O _ _ => ∀ u : D.what₂.Word, Formalism.MainNotions.S.Tr D u ≤ O.L.sc.b ^ (κ.C.CTu * (D.R.m : ℝ))) := by sorry
