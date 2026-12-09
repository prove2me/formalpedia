-- Prove2me | Theorems.hex_f0.hex_3a.Thm_DistanceLaplacianSNFCore_split_gcd_lcm_prod
-- name    : DistanceLaplacianSNFCore.split_gcd_lcm_prod
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:48:41.355417+00:00
-- url     : https://prove2.me/theorems/f03ae6de-7f0f-516e-b57c-00b5819c8ce3
-- title:
--   Split gcd lcm prod: Exact product identity: gcd(n, n+b) * lcm(n, n+b) = n * (n + b)
-- statement:
--   Exact product identity: gcd(n, n+b) * lcm(n, n+b) = n * (n + b).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianSNFCore.split_gcd_lcm_prod` from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-5AHVZ4F0J29WDREP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Distance Laplacians and Distance Signless Laplacians: Twin-Module Compression, Diameter-2 Join Congruence, Multipartite", AIRR.SCIENCE record ARR-2026-5AHVZ4F0J29WDREP, https://airr.science/papers/ARR-2026-5AHVZ4F0J29WDREP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L57-L60

theorem DistanceLaplacianSNFCore.split_gcd_lcm_prod (n b : Nat) :
    Nat.gcd n (n + b) * Nat.lcm n (n + b) = n * (n + b) := by sorry
