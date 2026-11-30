-- Prove2me | Theorems.hex_fe.hex_b4.Thm_Formalism_MainNotions_N_LocalShareBounds_bad_cases
-- name    : Formalism.MainNotions.N.LocalShareBounds.bad_cases
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:34:48.286592+00:00
-- url     : https://prove2.me/theorems/feb48de8-5ba9-5922-98b5-6a3081c3b657
-- title:
--   Local Share Bounds: bad cases
-- statement:
--   The Local Share Bounds construction uses the bad cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StmtLocFOfCountsAll.lean#L113-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StmtLocFOfCountsAll.lean#L113-L146

import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
import Definitions.hex_13.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_StmtLocFOfCountsAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.LocalShareBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial Filter Topology
variable (D : D7)
variable {D}

theorem Formalism.MainNotions.N.LocalShareBounds.bad_cases (k : Fin 2) (t : Tup D k) (hlab : ∀ v, IsLab D k (t v)) (hbad : ¬ goodAt D k t) :
    (∃ v, ¬ Squarefree (t v)) ∨ (∃ v, Eii D k (t v)) ∨
      (∃ v j, Eiii D k (D.nd.chiT k v j) (t v) ∨ Eiii D k (D.nd.chiT k v j)⁻¹ (t v)) ∨
      (∃ a ∈ Finset.Icc 1 (D.R.r / 2), ∀ v, Eiv D k a (t v)) ∨ (∀ v, Ev D k (t v)) := by sorry
