-- Prove2me | Theorems.hex_e2.hex_39.Thm_Formalism_MainNotions_UnusedSlot80_LevR_supp_fin
-- name    : Formalism.MainNotions.UnusedSlot80.LevR.supp_fin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:36:02.30213+00:00
-- url     : https://prove2.me/theorems/e2392720-798f-5829-96ef-ec4738013f5d
-- title:
--   Lev R: supp fin
-- statement:
--   The Lev R construction uses the supp fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalizationQuotientSeparatedDvd.lean#L44-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalizationQuotientSeparatedDvd.lean#L44-L54

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {R M : Type} [Field R] [AddCommGroup M] [Module R M]

theorem Formalism.MainNotions.UnusedSlot80.LevR.supp_fin {f : ℤ → M} {m : ℤ} (hm : ∀ k < m, f k = 0) (d : ℕ → M →ₗ[R] M) (k : ℤ) :
    (Function.support fun j : ℕ => d j (f (k - j))).Finite := by sorry
