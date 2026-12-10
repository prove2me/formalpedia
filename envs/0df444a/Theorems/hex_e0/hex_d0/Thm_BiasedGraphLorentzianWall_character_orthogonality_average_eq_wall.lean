-- Prove2me | Theorems.hex_e0.hex_d0.Thm_BiasedGraphLorentzianWall_character_orthogonality_average_eq_wall
-- name    : BiasedGraphLorentzianWall.character_orthogonality_average_eq_wall
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:58:17.962201+00:00
-- url     : https://prove2.me/theorems/e0d0f7a2-5024-5036-ba21-ab33c413a839
-- title:
--   Character orthogonality average eq wall: Theorem 3.1 (Character-orthogonality average equals `alpha_c(m) = 2m / (m - 1)`):
-- statement:
--   Theorem 3.1 (Character-orthogonality average equals `alpha_c(m) = 2m / (m - 1)`):
--       If the sum of `Re(chi(g))` over all `m` elements of a finite group `Gamma` is `0` with
--       `Re(chi(1)) = 1`, then the sum `S` of `Re(chi(g))` over the `m - 1` nontrivial elements
--       equals `-1`, so `sum_{g != 1} (2 - 2 Re(chi(g))) = 2*(m - 1) - 2*(-1) = 2*m`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BiasedGraphLorentzianWall.character_orthogonality_average_eq_wall` from `lean/BiasedGraphLorentzianWall.lean` (`ARR-2026-19688YG9VD9R0S14`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Simplex Lorentzian Wall for Biased-Graph Cycle-Rooted Spanning Forests: Exact 2r/(r-1) Threshold, Unitary Holonomy Optimality, and Isolated-Point ", AIRR.SCIENCE record ARR-2026-19688YG9VD9R0S14, https://airr.science/papers/ARR-2026-19688YG9VD9R0S14/ — lean/BiasedGraphLorentzianWall.lean#L120-L126

theorem BiasedGraphLorentzianWall.character_orthogonality_average_eq_wall (m S : Int) (horth : 1 + S = 0) :
    2 * (m - 1) - 2 * S = 2 * m := by sorry
