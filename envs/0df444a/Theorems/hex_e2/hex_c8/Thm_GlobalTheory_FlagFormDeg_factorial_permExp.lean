-- Prove2me | Theorems.hex_e2.hex_c8.Thm_GlobalTheory_FlagFormDeg_factorial_permExp
-- name    : GlobalTheory.FlagFormDeg.factorial_permExp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:01:30.17194+00:00
-- url     : https://prove2.me/theorems/e2c87201-b750-5584-b8dc-a1ef7bb48f41
-- title:
--   Flag Form Deg: factorial perm Exp
-- statement:
--   The Flag Form Deg construction uses the factorial perm Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L222-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L222-L229

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagFormDeg
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
omit [DecidableEq ι]

theorem GlobalTheory.FlagFormDeg.factorial_permExp (σ : ι → Equiv.Perm (Fin N)) :
    ∏ x, ((permExp σ x).factorial : ℝ) = (superFact N : ℝ) ^ Fintype.card ι := by sorry
