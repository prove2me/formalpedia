-- Prove2me | Theorems.hex_de.hex_27.Thm_Formalism_MainNotions_LemmaBAlt_costly_iff
-- name    : Formalism.MainNotions.LemmaBAlt.costly_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:00:32.281349+00:00
-- url     : https://prove2.me/theorems/de27ba24-c9cc-5cc1-88aa-9fc65c0d559c
-- title:
--   Lemma BAlt: costly iff
-- statement:
--   The Lemma BAlt construction uses the costly iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColOKOfPath.lean#L110-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColOKOfPath.lean#L110-L113

import Definitions.hex_2d.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnCongruence
import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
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

theorem Formalism.MainNotions.LemmaBAlt.costly_iff (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (j : ℕ) (h : j < N) :
    IsCostly mu c ⟨j, h⟩ ↔
      (colH (mu ⟨j, by omega⟩) c < colH (mu ⟨j + 1, by omega⟩) c ∧ r ≤ colH (mu ⟨j, by omega⟩) c) ∨
      (colH (mu ⟨j + 1, by omega⟩) c < colH (mu ⟨j, by omega⟩) c ∧ colH (mu ⟨j, by omega⟩) c ≤ r) := by sorry
