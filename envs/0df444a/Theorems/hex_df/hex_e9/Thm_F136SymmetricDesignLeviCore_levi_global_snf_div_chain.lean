-- Prove2me | Theorems.hex_df.hex_e9.Thm_F136SymmetricDesignLeviCore_levi_global_snf_div_chain
-- name    : F136SymmetricDesignLeviCore.levi_global_snf_div_chain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:13:00.700484+00:00
-- url     : https://prove2.me/theorems/dfe9c2bf-95a7-528a-ba29-1745421514ae
-- title:
--   Levi global snf div chain: 16. Coprime-order SNF divisibility tower check: 1 | lam, lam | lam*v, lam*v | k*lam*v over Int
-- statement:
--   16. Coprime-order SNF divisibility tower check: 1 | lam, lam | lam*v, lam*v | k*lam*v over Int.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F136SymmetricDesignLeviCore.levi_global_snf_div_chain` from `src/lean/SymmetricDesignLeviSNFCore.lean` (`ARR-2026-5Z9HKV2YWX9FABNT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral and Prime-Local Smith Normal Forms of Levi Graphs of Symmetric (v, k, lambda)-Designs Across Adjacency, Laplacian, Signless Laplacian, and Distance Ope", AIRR.SCIENCE record ARR-2026-5Z9HKV2YWX9FABNT, https://airr.science/papers/ARR-2026-5Z9HKV2YWX9FABNT/ â€” src/lean/SymmetricDesignLeviSNFCore.lean#L112-L115

theorem F136SymmetricDesignLeviCore.levi_global_snf_div_chain (k lam v : Int) :
    ((1 : Int) ∣ lam) ∧ (lam ∣ lam * v) ∧ (lam * v ∣ k * (lam * v)) := by sorry
