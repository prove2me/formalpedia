-- Prove2me | Theorems.hex_f7.hex_dd.Thm_Formalism_MainNotions_N_Ln34_RankInverseBounds_rank_eq_zero_of_smul
-- name    : Formalism.MainNotions.N.Ln34.RankInverseBounds.rank_eq_zero_of_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:59:18.414876+00:00
-- url     : https://prove2.me/theorems/f7dd0411-9fab-464a-9028-2ebed3b0b894
-- title:
--   Rank Inverse Bounds: rank eq zero of smul
-- statement:
--   The Rank Inverse Bounds construction uses the rank eq zero of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/RankInverseBounds.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/RankInverseBounds.lean#L33-L37

import Mathlib
import Definitions.hex_c5.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankInverseBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.RankInverseBounds
open Module
open scoped Classical
variable {O V : Type*} [CommRing O] [IsDomain O] [AddCommGroup V] [Module O V]

theorem Formalism.MainNotions.N.Ln34.RankInverseBounds.rank_eq_zero_of_smul {M : Type*} [AddCommGroup M] [Module O M] (a : O) (ha : a ≠ 0)
    (h : ∀ x : M, a • x = 0) : Module.rank O M = 0 := by sorry
