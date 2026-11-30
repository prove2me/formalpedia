-- Prove2me | Theorems.hex_e8.hex_c7.Thm_Formalism_MainNotions_LemmaBAlt_step_van
-- name    : Formalism.MainNotions.LemmaBAlt.step_van
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:16:26.249286+00:00
-- url     : https://prove2.me/theorems/e8c77491-d3b3-5836-b454-edc8a0789ae7
-- title:
--   Lemma BAlt: step van
-- statement:
--   The Lemma BAlt construction uses the step van property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/NmHContrPos.lean#L135-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/NmHContrPos.lean#L135-L161

import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
import Definitions.hex_cb.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_NmHContrPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.step_van (LL : LiftLetters (Fin N)) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (H : ColOK LL mu c)
    (j : ℕ) (h : j < N) (hc : IsCostly mu c ⟨j, h⟩) (m : Fin (r + K)) (hm : ¬ condUS LL ⟨j, h⟩ m)
    (J : Finset (Fin (r + K))) :
    (((colH (mu ⟨j, by omega⟩) c < colH (mu ⟨j + 1, by omega⟩) c ∧ 1 ≤ c) ∨
        (colH (mu ⟨j + 1, by omega⟩) c < colH (mu ⟨j, by omega⟩) c ∧ ¬ 1 ≤ c)) → m ∈ J →
      ¬ NmH c (colH (mu ⟨j, by omega⟩) c) (J.erase m)) ∧
    (((colH (mu ⟨j, by omega⟩) c < colH (mu ⟨j + 1, by omega⟩) c ∧ ¬ 1 ≤ c) ∨
        (colH (mu ⟨j + 1, by omega⟩) c < colH (mu ⟨j, by omega⟩) c ∧ 1 ≤ c)) → m ∉ J →
      ¬ NmH c (colH (mu ⟨j, by omega⟩) c) (insert m J)) := by sorry
