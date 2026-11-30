-- Prove2me | Theorems.hex_f3.hex_a4.Thm_GlobalTheory_Amp_NormalEx_Zr_left
-- name    : GlobalTheory.Amp.NormalEx.Zr_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:19:38.930912+00:00
-- url     : https://prove2.me/theorems/f3a49716-a7d7-52ab-8414-5c162d063cfb
-- title:
--   Normal Ex: Zr left
-- statement:
--   The Normal Ex construction uses the Zr left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRadicalNormalFormPairOfFlags.lean#L241-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRadicalNormalFormPairOfFlags.lean#L241-L244

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRadicalNormalFormPairOfFlags
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Amp.Rad
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NormalEx
variable {k r : ℕ}

theorem GlobalTheory.Amp.NormalEx.Zr_left (B : Fin r → Fin (k + 1) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ) (g : Mat k r) :
    Zr k r (pEl k r B S * g) = Zr k r g := by sorry
