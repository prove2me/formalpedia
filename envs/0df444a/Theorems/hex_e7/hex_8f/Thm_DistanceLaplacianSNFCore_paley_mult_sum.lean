-- Prove2me | Theorems.hex_e7.hex_8f.Thm_DistanceLaplacianSNFCore_paley_mult_sum
-- name    : DistanceLaplacianSNFCore.paley_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:49:58.280917+00:00
-- url     : https://prove2.me/theorems/e78f469c-e37c-5eda-b4b6-885b79e297c6
-- title:
--   Paley mult sum: Exact multiplicity sum for D^L(P(q)) and D^Q(P(q)) when q = 4*t + 1 (t >= 1):
-- statement:
--   Exact multiplicity sum for D^L(P(q)) and D^Q(P(q)) when q = 4*t + 1 (t >= 1):
--       2*t + 1 + (2*t - 1) + 1 = 4*t + 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianSNFCore.paley_mult_sum` from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-5AHVZ4F0J29WDREP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Distance Laplacians and Distance Signless Laplacians: Twin-Module Compression, Diameter-2 Join Congruence, Multipartite", AIRR.SCIENCE record ARR-2026-5AHVZ4F0J29WDREP, https://airr.science/papers/ARR-2026-5AHVZ4F0J29WDREP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L215-L219

theorem DistanceLaplacianSNFCore.paley_mult_sum (t : Nat) (ht : 1 <= t) :
    2 * t + 1 + (2 * t - 1) + 1 = 4 * t + 1 := by sorry
