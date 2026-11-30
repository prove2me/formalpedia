-- Prove2me | Theorems.hex_ed.hex_44.Thm_PeterfalviProblem_commute_inv_pow_of_normOne
-- name    : PeterfalviProblem.commute_inv_pow_of_normOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:37:53.590596+00:00
-- url     : https://prove2.me/theorems/ed446ec8-12c8-4fb0-9c37-2afb1381fae8
-- title:
--   Peterfalvi Problem: commute inv pow of norm One
-- statement:
--   For `s ∈ commSubgroup` and norm-one `u`, `a(s uᵉ)` commutes with `b(u^{e²})`. Apply
--   `commute_two_zero_of_mem` at `u`, write `d(u) = a(-uᵉ) · b(-u^{e²})`, and cancel the factor
--   `a(-uᵉ)`, which commutes with `a(s uᵉ)`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/CommutingSubgroup.lean#L110-L123
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/CommutingSubgroup.lean#L110-L123

import Definitions.hex_1f.hex_95.Def_PeterfalviProblem_Algebra_InverseClosedSubgroup
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.commute_inv_pow_of_normOne (data : Witness p q G) (hp : p = 3) {e : ℕ}
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {s : GaloisField p q} (hs : s ∈ commSubgroup data e) (u : normOneUnits p q) :
    Commute (layerFieldHom data 0 (Multiplicative.ofAdd (s * normOneVal u ^ e)))
      (layerFieldHom data 1 (Multiplicative.ofAdd (normOneVal u ^ (e * e)))) := by sorry
