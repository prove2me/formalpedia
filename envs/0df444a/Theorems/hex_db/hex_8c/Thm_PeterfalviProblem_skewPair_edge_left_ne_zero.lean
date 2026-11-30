-- Prove2me | Theorems.hex_db.hex_8c.Thm_PeterfalviProblem_skewPair_edge_left_ne_zero
-- name    : PeterfalviProblem.skewPair_edge_left_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:35:55.928804+00:00
-- url     : https://prove2.me/theorems/db8cb6b4-0f1e-4492-9b33-50dad7d2fd03
-- title:
--   Peterfalvi Problem: skew Pair edge left ne zero
-- statement:
--   `δ₀ = r₀ᵉ - p₀ᵉ ≠ 0` when `p₀ ≠ r₀`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L215-L220
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L215-L220

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.skewPair_edge_left_ne_zero {e : ℕ}
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    {p₀ r₀ : normOneUnits p q} (hne : normOneVal p₀ ≠ normOneVal r₀) :
    normOneVal r₀ ^ e - normOneVal p₀ ^ e ≠ 0 := by sorry
