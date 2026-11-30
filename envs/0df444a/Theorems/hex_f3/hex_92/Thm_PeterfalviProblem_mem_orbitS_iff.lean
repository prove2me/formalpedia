-- Prove2me | Theorems.hex_f3.hex_92.Thm_PeterfalviProblem_mem_orbitS_iff
-- name    : PeterfalviProblem.mem_orbitS_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:34:36.13307+00:00
-- url     : https://prove2.me/theorems/f392fb10-74e2-5edd-980d-073e8a49d1cc
-- title:
--   Peterfalvi Problem: mem orbit S iff
-- statement:
--   The conjugates of `x` are the elements `σ(inl u)` with `u` a norm-one unit. Conjugation by
--   `σ(inr u)` sends `x` to `σ(inl u⁻¹)` (`inr_inv_mul_primeLineGenerator_mul_inr`).
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FrobeniusPower.lean#L37-L58
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FrobeniusPower.lean#L37-L58

import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Definitions.hex_7c.hex_af.Def_PeterfalviProblem_Proof_FrobeniusPower
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.mem_orbitS_iff (data : Witness p q G) {s : G} :
    s ∈ orbitS data ↔ ∃ u : normOneUnits p q,
      s = data.sigma (SemidirectProduct.inl (Multiplicative.ofAdd
        (((u : (GaloisField p q)ˣ) : GaloisField p q)))) := by sorry
