-- Prove2me | Theorems.hex_e1.hex_93.Thm_DistanceLaplacianSNFCore_paley_coprime_3q_mL
-- name    : DistanceLaplacianSNFCore.paley_coprime_3q_mL
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:49:46.237523+00:00
-- url     : https://prove2.me/theorems/e1932f2c-5cfb-558e-9aba-3b19d95b6676
-- title:
--   Paley coprime 3q m L: Unconditional coprimality gcd(3*q, m_L) = 1 for q = 4*t + 1
-- statement:
--   Unconditional coprimality gcd(3*q, m_L) = 1 for q = 4*t + 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianSNFCore.paley_coprime_3q_mL` from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-5AHVZ4F0J29WDREP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Distance Laplacians and Distance Signless Laplacians: Twin-Module Compression, Diameter-2 Join Congruence, Multipartite", AIRR.SCIENCE record ARR-2026-5AHVZ4F0J29WDREP, https://airr.science/papers/ARR-2026-5AHVZ4F0J29WDREP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L199-L208

theorem DistanceLaplacianSNFCore.paley_coprime_3q_mL (t : Nat) : Nat.gcd (3 * (4 * t + 1)) (9 * t + 2) = 1 := by sorry
