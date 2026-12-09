-- Prove2me | Theorems.hex_fc.hex_f0.Thm_F136SymmetricDesignLeviCore_levi_away_from_k_dim
-- name    : F136SymmetricDesignLeviCore.levi_away_from_k_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:11:37.087325+00:00
-- url     : https://prove2.me/theorems/fcf0dede-422e-5e7b-af3f-f9ac0a84226e
-- title:
--   Levi away from k dim: 2. Away from p | k, Levi Laplacian dimension split: v + 1 + (v - 2) + 1 = 2*v (for v >= 2)
-- statement:
--   2. Away from p | k, Levi Laplacian dimension split: v + 1 + (v - 2) + 1 = 2*v (for v >= 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F136SymmetricDesignLeviCore.levi_away_from_k_dim` from `src/lean/SymmetricDesignLeviSNFCore.lean` (`ARR-2026-5Z9HKV2YWX9FABNT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral and Prime-Local Smith Normal Forms of Levi Graphs of Symmetric (v, k, lambda)-Designs Across Adjacency, Laplacian, Signless Laplacian, and Distance Ope", AIRR.SCIENCE record ARR-2026-5Z9HKV2YWX9FABNT, https://airr.science/papers/ARR-2026-5Z9HKV2YWX9FABNT/ â€” src/lean/SymmetricDesignLeviSNFCore.lean#L21-L22

theorem F136SymmetricDesignLeviCore.levi_away_from_k_dim (v : Nat) (hv : 2 <= v) :
    v + 1 + (v - 2) + 1 = 2 * v := by sorry
