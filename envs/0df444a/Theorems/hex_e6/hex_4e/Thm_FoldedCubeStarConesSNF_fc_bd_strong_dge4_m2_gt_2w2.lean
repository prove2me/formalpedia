-- Prove2me | Theorems.hex_e6.hex_4e.Thm_FoldedCubeStarConesSNF_fc_bd_strong_dge4_m2_gt_2w2
-- name    : FoldedCubeStarConesSNF.fc_bd_strong_dge4_m2_gt_2w2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:15:21.549803+00:00
-- url     : https://prove2.me/theorems/e64ebb6c-2449-517f-8b8f-90f8cf4a8384
-- title:
--   Fc bd strong dge4 m2 gt 2w2: Strong theta=2 d>=4: M2 > 2*W2 locks asymptotic corridors and kills all collapses
-- statement:
--   Strong theta=2 d>=4: M2 > 2*W2 locks asymptotic corridors and kills all collapses.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FoldedCubeStarConesSNF.fc_bd_strong_dge4_m2_gt_2w2` from `src/lean/FoldedCubeStarConesSNFCore.lean` (`ARR-2026-32XZVAKQZ49XCS73`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotien", AIRR.SCIENCE record ARR-2026-32XZVAKQZ49XCS73, https://airr.science/papers/ARR-2026-32XZVAKQZ49XCS73/ — src/lean/FoldedCubeStarConesSNFCore.lean#L491-L520

theorem FoldedCubeStarConesSNF.fc_bd_strong_dge4_m2_gt_2w2 (d m : Nat) (hd : 4 ≤ d) (hm : 2 ≤ m) :
    2 * ((d + 2) * (d + 2) * m - (d + 3) * (d + 3)) < 2 ^ d * ((d + 1) * (m - 1) - 2) := by sorry
