-- Prove2me | Theorems.hex_fd.hex_a4.Thm_Formalism_MainNotions_FamCore_level_primes_admissible
-- name    : Formalism.MainNotions.FamCore.level_primes_admissible
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:24:32.266702+00:00
-- url     : https://prove2.me/theorems/fda46e26-4b09-45cd-bd07-0c76e2e2eb1b
-- title:
--   Fam Core: level primes admissible
-- statement:
--   The Fam Core construction uses the level primes admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/FamCore.lean#L158-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/FamCore.lean#L158-L161

import Definitions.hex_8c.hex_46.Def_Formalism_SharpRestriction_DFam
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.FamCore.level_primes_admissible {eps : ℝ} (Fm : FamCore eps) (x : ℝ) (i : Fm.Ix x) (u : (Fm.D x i).what₂.Word) :
    (Fm.L x i).AdmT u ((Fm.D x i).mem u).A.T := by sorry
