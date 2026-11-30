-- Prove2me | Theorems.hex_ef.hex_8d.Thm_Formalism_MainNotions_N_PreambleDegrees_deg_two
-- name    : Formalism.MainNotions.N.PreambleDegrees.deg_two
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:32:37.623139+00:00
-- url     : https://prove2.me/theorems/ef8d836b-3838-52fc-aab9-b2b1a684aec0
-- title:
--   Preamble Degrees: deg two
-- statement:
--   The Preamble Degrees construction uses the deg two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FinrankMaxUnramifiedSubfieldPadicFinExtPos.lean#L61-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FinrankMaxUnramifiedSubfieldPadicFinExtPos.lean#L61-L80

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

theorem Formalism.MainNotions.N.PreambleDegrees.deg_two (K : FinExt l) (y : Om l) (hy : y ^ 2 = -(l : Om l))
    (hK : K.1 = K0 K ⊔ IntermediateField.adjoin ℚ_[l] {y}) :
    finrank ℚ_[l] ↥K.1 = finrank ℚ_[l] ↥(K0 K) * 2 := by sorry
