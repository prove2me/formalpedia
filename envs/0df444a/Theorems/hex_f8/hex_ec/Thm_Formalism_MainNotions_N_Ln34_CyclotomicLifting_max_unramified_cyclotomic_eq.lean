-- Prove2me | Theorems.hex_f8.hex_ec.Thm_Formalism_MainNotions_N_Ln34_CyclotomicLifting_max_unramified_cyclotomic_eq
-- name    : Formalism.MainNotions.N.Ln34.CyclotomicLifting.max_unramified_cyclotomic_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:29:56.513458+00:00
-- url     : https://prove2.me/theorems/f8ecdcc5-8954-5e21-b4c4-343303e822b3
-- title:
--   Cyclotomic Lifting: max unramified cyclotomic eq
-- statement:
--   The Cyclotomic Lifting construction uses the max unramified cyclotomic eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LiftPfA.lean#L53-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LiftPfA.lean#L53-L63

import Definitions.hex_3d.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalFormOfThreeInputs
import Definitions.hex_dd.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_ce.hex_87.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LiftPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CyclotomicLifting
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.N.Ln34.CyclotomicLifting.max_unramified_cyclotomic_eq (K : FinExt l) : K0 (cycL K) = K0 K := by sorry
