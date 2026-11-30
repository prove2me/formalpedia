-- Prove2me | Theorems.hex_e6.hex_b8.Thm_V7_Stage3BelowTwoS3F_eval_phaseOne_shape
-- name    : V7.Stage3BelowTwoS3F.eval_phaseOne_shape
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:56:23.256469+00:00
-- url     : https://prove2.me/theorems/e6b89535-e87b-43cc-be81-15bd26693730
-- title:
--   Stage3 Below Two S3 F: eval phase One shape
-- statement:
--   The Stage3 Below Two S3 F construction uses the eval phase One shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Semantics.lean#L201-L291
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Semantics.lean#L201-L291

import Definitions.hex_19.hex_a4.Def_V7_Proofs_Stage3BelowTwoS3F_Shapes
import Definitions.hex_65.hex_f6.Def_V7_Proofs_Stage3BelowTwoS3F_Semantics
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
attribute [local instance] V7.Stage3BelowTwoS3F.semanticsPropDecidable

theorem V7.Stage3BelowTwoS3F.eval_phaseOne_shape (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (k fuel : ℕ)
    (horizonEq : k + fuel = horizon p eps M D)
    (hP : ∀ j < k, cocoPairHolds p M
      (phaseOneObs p eps M D x0 oracle j)
      (phaseOneObs p eps M D x0 oracle (j + 1)))
    (hlarge : eps < lpNorm (conjugateExponent p)
      (phaseOneObs p eps M D x0 oracle k).gradient) :
    ∃ m₁ m₂, FullShape p eps M D x0 oracle
      (Program.eval oracle (phaseOneBudget (horizon p eps M D) fuel)
        (phaseOneProgram p eps M D x0 (horizon p eps M D) k
          (phaseOneState p eps M D x0 oracle k)
          (phaseOneObs p eps M D x0 oracle k)
          (phaseOneChecks p eps M D x0 oracle k) fuel)
        (phaseOneNewTrace p eps M D x0 oracle k)) m₁ m₂ := by sorry
