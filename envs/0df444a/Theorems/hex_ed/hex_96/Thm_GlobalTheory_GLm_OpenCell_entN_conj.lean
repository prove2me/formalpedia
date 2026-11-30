-- Prove2me | Theorems.hex_ed.hex_96.Thm_GlobalTheory_GLm_OpenCell_entN_conj
-- name    : GlobalTheory.GLm.OpenCell.entN_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:25:03.812126+00:00
-- url     : https://prove2.me/theorems/ed960b41-77d4-536b-a639-5fabbca33ffa
-- title:
--   Open Cell: ent N conj
-- statement:
--   The Open Cell construction uses the ent N conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfUniUp.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfUniUp.lean#L76-L79

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_27.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfUniUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.OpenCell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
variable {a b : ℕ} {σ : Equiv.Perm (Fin (a + b))}
  (hσ : ∀ j : Fin (a + b), (σ j : ℕ) = if (j : ℕ) < a then b + j else j - a)
include hσ

theorem GlobalTheory.GLm.OpenCell.entN_conj (x : Gn g (a + b)) {i j : ℕ} (hi : i < a + b) (hj : j < a + b) :
    entN (((pm g σ)⁻¹ * x * pm g σ : Gn g (a + b)) : Mt g (a + b)) i j =
      entN (x : Mt g (a + b)) (if i < a then b + i else i - a) (if j < a then b + j else j - a) := by sorry
