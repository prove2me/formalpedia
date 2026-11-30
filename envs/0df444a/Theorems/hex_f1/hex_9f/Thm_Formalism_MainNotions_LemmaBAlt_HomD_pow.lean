-- Prove2me | Theorems.hex_f1.hex_9f.Thm_Formalism_MainNotions_LemmaBAlt_HomD_pow
-- name    : Formalism.MainNotions.LemmaBAlt.HomD.pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:50:07.144739+00:00
-- url     : https://prove2.me/theorems/f19f0206-f47b-5a82-8957-e6aa598a33fb
-- title:
--   Hom D: pow
-- statement:
--   The Hom D construction uses the pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnMultidegree.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnMultidegree.lean#L48-L52

import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
import Definitions.hex_15.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnMultidegree
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow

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
variable {R : Type*} [CommRing R] {N k : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.HomD.pow {d : Fin N → ℕ} {F : MvPolynomial (Fin N × Fin k) R} (hF : HomD d F) (Q : ℕ) :
    HomD (Q • d) (F ^ Q) := by sorry
