-- Prove2me | Theorems.hex_ec.hex_bd.Thm_Formalism_MainNotions_N_PreambleDegrees_finrank_sup_adjoin
-- name    : Formalism.MainNotions.N.PreambleDegrees.finrank_sup_adjoin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:56:36.832934+00:00
-- url     : https://prove2.me/theorems/ecbd7c60-cd43-5c6b-9a17-5c93de6c97c1
-- title:
--   Preamble Degrees: finrank sup adjoin
-- statement:
--   The Preamble Degrees construction uses the finrank sup adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FinrankMaxUnramifiedSubfieldPadicFinExtPos.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FinrankMaxUnramifiedSubfieldPadicFinExtPos.lean#L12-L16

import Definitions.hex_b5.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementOfDegreeAndBound
import Definitions.hex_85.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdOneSubPrimitiveRoots
import Definitions.hex_dd.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinrankMaxUnramifiedSubfieldPadicFinExtPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PreambleDegrees
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.PreambleDegrees.Loc Module
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.N.PreambleDegrees.finrank_sup_adjoin (F : IntermediateField ℚ_[l] (Om l)) (y : Om l) :
    finrank ℚ_[l] ↥(F ⊔ IntermediateField.adjoin ℚ_[l] {y}) = finrank ℚ_[l] ↥F * (minpoly F y).natDegree := by sorry
