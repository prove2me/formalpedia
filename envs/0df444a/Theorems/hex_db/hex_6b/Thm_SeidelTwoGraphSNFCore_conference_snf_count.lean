-- Prove2me | Theorems.hex_db.hex_6b.Thm_SeidelTwoGraphSNFCore_conference_snf_count
-- name    : SeidelTwoGraphSNFCore.conference_snf_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:51:52.713067+00:00
-- url     : https://prove2.me/theorems/db6b98ef-d274-52f6-9349-11a0f68c7e74
-- title:
--   Conference snf count: 14. Theorem 5.1(i): Conference matrix C_{q+1} (q = 4*k + 1) order balance (2k+1) + (2k+1) = 4k+2
-- statement:
--   14. Theorem 5.1(i): Conference matrix C_{q+1} (q = 4*k + 1) order balance (2k+1) + (2k+1) = 4k+2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelTwoGraphSNFCore.conference_snf_count` from `src/lean/SeidelTwoGraphSNFCore.lean` (`ARR-2026-0SPKZHRP9H917BHH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Seidel Matrices and Two-Graphs: Modulo-4 2-Adic Trichotomy, Unconditional Twin Compression, Complete Multipartite Laws,", AIRR.SCIENCE record ARR-2026-0SPKZHRP9H917BHH, https://airr.science/papers/ARR-2026-0SPKZHRP9H917BHH/ â€” src/lean/SeidelTwoGraphSNFCore.lean#L145-L148

theorem SeidelTwoGraphSNFCore.conference_snf_count (k : Nat) :
    (2 * k + 1) + (2 * k + 1) = (4 * k + 1) + 1 := by sorry
