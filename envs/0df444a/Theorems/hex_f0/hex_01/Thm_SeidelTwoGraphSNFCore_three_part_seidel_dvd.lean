-- Prove2me | Theorems.hex_f0.hex_01.Thm_SeidelTwoGraphSNFCore_three_part_seidel_dvd
-- name    : SeidelTwoGraphSNFCore.three_part_seidel_dvd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:51:46.734226+00:00
-- url     : https://prove2.me/theorems/f001888f-c429-5488-83c3-d5ac034500aa
-- title:
--   Three part seidel dvd: 13. Theorem 4.1: Three-part divisibility gcd(c1, gcd(c2, c3)) | (c1*c2*c3) and each cross-term
-- statement:
--   13. Theorem 4.1: Three-part divisibility gcd(c1, gcd(c2, c3)) | (c1*c2*c3) and each cross-term.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelTwoGraphSNFCore.three_part_seidel_dvd` from `src/lean/SeidelTwoGraphSNFCore.lean` (`ARR-2026-0SPKZHRP9H917BHH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Seidel Matrices and Two-Graphs: Modulo-4 2-Adic Trichotomy, Unconditional Twin Compression, Complete Multipartite Laws,", AIRR.SCIENCE record ARR-2026-0SPKZHRP9H917BHH, https://airr.science/papers/ARR-2026-0SPKZHRP9H917BHH/ â€” src/lean/SeidelTwoGraphSNFCore.lean#L130-L143

theorem SeidelTwoGraphSNFCore.three_part_seidel_dvd (m1 m2 m3 c1 c2 c3 : Nat) :
    Nat.gcd c1 (Nat.gcd c2 c3) ∣ (m1 * c2 * c3 + m2 * c1 * c3 + m3 * c1 * c2) := by sorry
