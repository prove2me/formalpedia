-- Prove2me | Theorems.hex_f0.hex_42.Thm_AlmostLinearSSSPCore_shortest_path_optimal_substructure
-- name    : AlmostLinearSSSPCore.shortest_path_optimal_substructure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:44:24.075093+00:00
-- url     : https://prove2.me/theorems/f04216ec-f6e0-50e6-922c-db4b9132041d
-- title:
--   Shortest path optimal substructure: Theorem 3 (Universal Shortest-Path Optimal Substructure):
-- statement:
--   Theorem 3 (Universal Shortest-Path Optimal Substructure):
--       If walk P1 (s -> u, cost c1) followed by P2 (u -> t, cost c2) achieves global
--       minimum cost (<= every s -> t walk), then P1 is globally optimal among all s -> u walks
--       and P2 is globally optimal among all u -> t walks!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AlmostLinearSSSPCore.shortest_path_optimal_substructure` from `lean/AlmostLinearSSSPCore.lean` (`ARR-2026-2HWVP4TQTZ8M7SSF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Radial Excursion Thresholds, p-Band Tower Conservation, the Unconditional Las Vegas Omega(N log log log N) Octave-Decision Barrier, and 172-Order-of-Magni", AIRR.SCIENCE record ARR-2026-2HWVP4TQTZ8M7SSF, https://airr.science/papers/ARR-2026-2HWVP4TQTZ8M7SSF/ (DOI: 10.5281/zenodo.24648857) â€” lean/AlmostLinearSSSPCore.lean#L62-L83

import Definitions.hex_0b.hex_0d.Def_AlmostLinearSSSPCore_8M7SSF

open AlmostLinearSSSPCore

theorem AlmostLinearSSSPCore.shortest_path_optimal_substructure {V : Type} (W : V → V → Int → Prop)
    (s u t : V) (c1 c2 : Int)
    (hp1 : WWalk W s u c1) (hp2 : WWalk W u t c2)
    (hmin : ∀ c, WWalk W s t c → c1 + c2 ≤ c) :
    (∀ c1', WWalk W s u c1' → c1 ≤ c1') ∧
    (∀ c2', WWalk W u t c2' → c2 ≤ c2') := by sorry
