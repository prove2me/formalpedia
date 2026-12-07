-- Prove2me | Theorems.hex_e1.hex_ac.Thm_GlobalTheory_FinalJoin2_exists_record_over_choices
-- name    : GlobalTheory.FinalJoin2.exists_record_over_choices
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:36:39.860505+00:00
-- url     : https://prove2.me/theorems/e1ac92c3-cde5-5bf3-94a6-9b09ea76c582
-- title:
--   Final Join2: exists record over choices
-- statement:
--   The Final Join2 construction uses the exists record over choices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsRecordOverChoices.lean#L41-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsRecordOverChoices.lean#L41-L92

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_4d.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeCoprimeSmallConductor
import Definitions.hex_7d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsExplicitParameters
import Definitions.hex_4d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLevChOfLevelPrime
import Definitions.hex_1c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HostExOfPublished
import Definitions.hex_8a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormPrimesAndLevelPrime
import Definitions.hex_58.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SmallPrimeOneOfTzRat
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowNumAt
import Definitions.hex_b2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsStdLarge
import Definitions.hex_55.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeZBaseOfPowLeN
import Definitions.hex_ac.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBaseOfRich
import Definitions.hex_fe.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_JointQOfSmallField
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HostSzOfSizes
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsRayIntermediateField
import Definitions.hex_ed.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ErrorDataOfNormGeneratorsStatement
import Definitions.hex_6c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsStagesWithDeltaStatement
import Definitions.hex_c1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardFrameOfDiagonalStages
import Definitions.hex_5b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRecordOverChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinalJoin2
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
open GlobalTheory.FieldSize GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 Formalism.L2.Pj Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons GlobalTheory.RunJoin
open GlobalTheory.Mem
open GlobalTheory.EX.OB
set_option maxHeartbeats 1000000

theorem GlobalTheory.FinalJoin2.exists_record_over_choices (hR : GlobalTheory.NT.RayField) (eps cD ch : ℝ) (C : FC) (h0 : 0 < eps) (h1 : eps < 1 / 52)
    (hC : Std C) (hcD : 0 ≤ cD) (hch : 402 ≤ ch) : ∃ x0 : ℝ, ∀ (s : Scale) (P : PreCh) (q1 : ℕ)
      (a b : P.R.A → ℤ) (c : P.Word → Fin (P.R.k - 2) → Bool) (Lv : LevCh P), s.eps = eps → x0 ≤ s.x →
      ChOK s C cD ch P q1 a b c → Lv.GamP = GamS C s P.R →
      ∃ D : D7, JointQ D ∧ Nonempty (ErrX D) ∧ DV.KapDef D ∧ HostArith D.host ∧
        ∃ L : SizeData₂ D, L.sc = s ∧ Val C cD ch L := by sorry
