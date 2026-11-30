-- Prove2me | Theorems.hex_de.hex_9b.Thm_GlobalTheory_RealPar_Cover_vogan_add
-- name    : GlobalTheory.RealPar.Cover.vogan_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:31:21.124295+00:00
-- url     : https://prove2.me/theorems/de9b9157-4811-5de5-8a2a-af6fefa10c06
-- title:
--   Cover: vogan add
-- statement:
--   The Cover construction uses the vogan add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NotTrivialAndTwist.lean#L239-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NotTrivialAndTwist.lean#L239-L242

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Definitions.hex_18.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TorusWeightVectorIffCartanWeightVector
import Definitions.hex_c8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimKStableSubspaceKFiniteLie
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Matrix MeasureTheory
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.Cover
variable {p q n : ℕ} {T : GrpData p q}

theorem GlobalTheory.RealPar.Cover.vogan_add (μ : Ix p q → ℚ) (c : ℚ) :
    vogan (fun a => μ a + c) = vogan μ + 2 * c * ∑ a, μ a + ∑ a : Ix p q, (2 * c * rhoOfIndex a + c ^ 2) := by sorry
