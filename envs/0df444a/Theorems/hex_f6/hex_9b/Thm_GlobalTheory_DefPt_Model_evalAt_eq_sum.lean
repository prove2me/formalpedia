-- Prove2me | Theorems.hex_f6.hex_9b.Thm_GlobalTheory_DefPt_Model_evalAt_eq_sum
-- name    : GlobalTheory.DefPt.Model.evalAt_eq_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:28:38.560128+00:00
-- url     : https://prove2.me/theorems/f69b29ea-c76b-5f13-8038-3221bfe5a914
-- title:
--   Model: eval At eq sum
-- statement:
--   The Model construction uses the eval At eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L93-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L93-L97

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTvalNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefPt GlobalTheory.DefPt.Model
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl MvPolynomial GlobalTheory.DefPt
open scoped Matrix
variable {T : Type} [Fintype T] [DecidableEq T] {N : T → ℕ} {n : ℕ}

theorem GlobalTheory.DefPt.Model.evalAt_eq_sum (la : Fin n → ℕ) {K : Type} [Field K] [CharZero K] (y : Matrix (Fin n) (Fin n) K) (f : nabla la K) :
    evalAt y f.1 = ∑ i, (basis la K).repr f i * evalAt y (map (Int.castRingHom K) (intVec la i)) := by sorry
