-- Prove2me | Theorems.hex_fb.hex_65.Thm_GlobalTheory_T_charpoly_monoidAlgebraLift_eq_of_charpoly_eq
-- name    : GlobalTheory.T.charpoly_monoidAlgebraLift_eq_of_charpoly_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:14:40.140215+00:00
-- url     : https://prove2.me/theorems/fb65b5ff-a9cf-4983-9d0c-90fce1da78ec
-- title:
--   T: charpoly monoid Algebra Lift eq of charpoly eq
-- statement:
--   The T construction uses the charpoly monoid Algebra Lift eq of charpoly eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharpolyMonoidAlgebraLiftEqOfCharpolyEqStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharpolyMonoidAlgebraLiftEqOfCharpolyEqStatement.lean#L6-L7

import Mathlib
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyMonoidAlgebraLiftEqOfCharpolyEq
import Mathlib
import Definitions.hex_dd.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyMonoidAlgebraLiftEqOfCharpolyEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.charpoly_monoidAlgebraLift_eq_of_charpoly_eq : ∀ {k G : Type} [Field k] [Monoid G] (n : ℕ) (ρ σ : G →* Matrix (Fin n) (Fin n) k), (∀ g, (ρ g).charpoly = (σ g).charpoly) → ∀ a : MonoidAlgebra k G, (MonoidAlgebra.lift k (Matrix (Fin n) (Fin n) k) G ρ a).charpoly = (MonoidAlgebra.lift k (Matrix (Fin n) (Fin n) k) G σ a).charpoly := by sorry
