-- Prove2me | Theorems.hex_e0.hex_44.Thm_PeterfalviProblem_exists_odd_cube_exponent
-- name    : PeterfalviProblem.exists_odd_cube_exponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:32:09.82497+00:00
-- url     : https://prove2.me/theorems/e044c855-3b45-54be-98c6-4cafa237eeef
-- title:
--   Peterfalvi Problem: exists odd cube exponent
-- statement:
--   **The exponent of a witness.** For `p = 3` and odd `q`, there is an odd `e` such that
--   `z^{e³} = z` for every `z ∈ 𝔽_{3^q}` and `g w = wᵉ g` for every `w ∈ σ(U)`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/Exponent.lean#L28-L191
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/Exponent.lean#L28-L191

import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Definitions.hex_21.hex_be.Def_PeterfalviProblem_Proof_Exponent
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.exists_odd_cube_exponent (data : Witness p q G) (hp : p = 3)
    (hqprime : q.Prime) (hqodd : Odd q) :
    ∃ e : ℕ, Odd e ∧ (∀ z : GaloisField p q, z ^ (e * e * e) = z) ∧
      (∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data) := by sorry
