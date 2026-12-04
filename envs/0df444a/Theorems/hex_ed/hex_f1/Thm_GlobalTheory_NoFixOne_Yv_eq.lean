-- Prove2me | Theorems.hex_ed.hex_f1.Thm_GlobalTheory_NoFixOne_Yv_eq
-- name    : GlobalTheory.NoFixOne.Yv_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:45:30.232632+00:00
-- url     : https://prove2.me/theorems/edf19576-1e82-5191-aee3-9c1c9c61c52a
-- title:
--   No Fix One: Yv eq
-- statement:
--   The No Fix One construction uses the Yv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L114-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L114-L118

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

theorem GlobalTheory.NoFixOne.Yv_eq (v u : Fin Q → ℂ) :
    Yv (P := P) v u = ∑ a, ∑ b, (v a * u b) • Eab (Sum.inr a : Ix P Q) (Sum.inr b) := by sorry
