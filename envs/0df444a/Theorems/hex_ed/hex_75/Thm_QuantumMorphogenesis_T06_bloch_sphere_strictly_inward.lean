-- Prove2me | Theorems.hex_ed.hex_75.Thm_QuantumMorphogenesis_T06_bloch_sphere_strictly_inward
-- name    : QuantumMorphogenesis.T06_bloch_sphere_strictly_inward
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:15:42.621996+00:00
-- url     : https://prove2.me/theorems/ed759e8a-215c-5a99-96f0-a44777b060a0
-- title:
--   T06 bloch sphere strictly inward: T06: Scaled Bloch-sphere inward drift strictly negative when gz > 0 and z0^2 < S^2 (scaled by S)
-- statement:
--   T06: Scaled Bloch-sphere inward drift strictly negative when gz > 0 and z0^2 < S^2 (scaled by S).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMorphogenesis.T06_bloch_sphere_strictly_inward` from `lean/QuantumMorphogenesis.lean` (`ARR-2026-4ZTB1WN1HX9JST5G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Morphogenesis: Equal-Diffusion Lindblad-Turing Instability, Exact Reactivity-Dispersion Equivalence, and Bloch-Ball Pattern Formation", AIRR.SCIENCE record ARR-2026-4ZTB1WN1HX9JST5G, https://airr.science/papers/ARR-2026-4ZTB1WN1HX9JST5G/ — lean/QuantumMorphogenesis.lean#L92-L99

theorem QuantumMorphogenesis.T06_bloch_sphere_strictly_inward (z z0 S gp gz : Int)
    (hgp : 0 ≤ gp) (hgz : 0 < gz) (hz : z * z ≤ S * S) (hz0 : z0 * z0 < S * S) :
    -(2 * gp * (S * S - z * z)) - gz * ((z - z0) * (z - z0) + (S * S - z0 * z0)) < 0 := by sorry
