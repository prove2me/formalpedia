-- Prove2me | Theorems.hex_f7.hex_09.Thm_Formalism_MainNotions_N_Ln34_RankInverseBounds_step
-- name    : Formalism.MainNotions.N.Ln34.RankInverseBounds.step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:21:47.786049+00:00
-- url     : https://prove2.me/theorems/f7091939-907f-4a5e-98aa-46459600fc3d
-- title:
--   Rank Inverse Bounds: step
-- statement:
--   The Rank Inverse Bounds construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/RankInverseBounds.lean#L39-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/RankInverseBounds.lean#L39-L133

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

theorem Formalism.MainNotions.N.Ln34.RankInverseBounds.step (γ : V →ₗ[O] V) (K' : Submodule O V) (hK : ∀ x ∈ K', γ x ∈ K')
    (F0 F1 : Submodule O V) (c : O) (h10 : F1 ≤ F0) (hγ : ∀ x ∈ F0, γ x - c • x ∈ F1) :
    Module.rank O (InvQ γ K' F0) ≤ Module.rank O (InvQ γ K' F1) +
      (if c = 1 then Module.rank O (Gr F0 F1) else 0) := by sorry
