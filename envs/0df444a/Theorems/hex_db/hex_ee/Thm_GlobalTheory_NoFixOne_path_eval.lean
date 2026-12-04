-- Prove2me | Theorems.hex_db.hex_ee.Thm_GlobalTheory_NoFixOne_path_eval
-- name    : GlobalTheory.NoFixOne.path_eval
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:34:36.993479+00:00
-- url     : https://prove2.me/theorems/dbee77bd-d9d0-5743-95d4-429e9ef13b72
-- title:
--   No Fix One: path eval
-- statement:
--   The No Fix One construction uses the path eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L189-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L189-L194

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_73.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.NoFixOne
open MvPolynomial Formalism.BasicNotions.TH
variable {P Q R S : ℕ}

theorem GlobalTheory.NoFixOne.path_eval (pt : Ix P Q × Ix R S → ℂ) (v : Fin Q → ℂ) (w : Fin R → ℂ) (g : Pol P Q R S) :
    Polynomial.eval 1 (aeval (path pt v w) g) = MvPolynomial.eval pt g := by sorry
