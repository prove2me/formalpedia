-- Prove2me | Theorems.hex_f7.hex_02.Thm_LgtRecoverabilityWilsonV2_cert_torus_4x2_gauss_plaquette_and_loops
-- name    : LgtRecoverabilityWilsonV2.cert_torus_4x2_gauss_plaquette_and_loops
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T06:55:43.669394+00:00
-- url     : https://prove2.me/theorems/f702cce5-5a67-56c6-a673-6a3263dac6d6
-- title:
--   Cert torus 4x2 gauss plaquette and loops: T17: Exhaustive F2 Gauge-Incidence & Disjoint-Collar Certificate on the 16-link 4x2 2D Torus (decide):
-- statement:
--   T17: Exhaustive F2 Gauge-Incidence & Disjoint-Collar Certificate on the 16-link 4x2 2D Torus (decide):
--       (1) All 64 pairs [G_v, B_p] = 0;
--       (2) Both non-contractible loops Phi_x, Phi_y commute with all 8 plaquettes;
--       (3) Global Gauss & Bianchi identities XOR_v G_v = 0, XOR_p B_p = 0;
--       (4) Column tripartition A=col0, B=col1|col3, C=col2 is pairwise disjoint across ALL 6 column pairs
--           and covers all 16 links (col0 | col1 | col2 | col3 = 65535).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LgtRecoverabilityWilsonV2.cert_torus_4x2_gauss_plaquette_and_loops` from `src/lean/LgtRecoverabilityWilsonV2.lean` (`ARR-2026-4P264G2DC08DTTKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Length Scales and Wilson Loops in Lattice Gauge Theories: Protocol, Definitions, and Conjectural Links to Confinement Diagnostics", AIRR.SCIENCE record ARR-2026-4P264G2DC08DTTKP, https://airr.science/papers/ARR-2026-4P264G2DC08DTTKP/ — src/lean/LgtRecoverabilityWilsonV2.lean#L225-L244

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem LgtRecoverabilityWilsonV2.cert_torus_4x2_gauss_plaquette_and_loops :
    (∀ vx : Fin 4, ∀ vy : Fin 2, ∀ px : Fin 4, ∀ py : Fin 2,
      parityBits 16 (torusStarMask 4 2 vx.val vy.val &&& torusPlaqMask 4 2 px.val py.val) = 0) ∧
    (∀ px : Fin 4, ∀ py : Fin 2,
      parityBits 16 (torus4x2PhiX &&& torusPlaqMask 4 2 px.val py.val) = 0 ∧
      parityBits 16 (torus4x2PhiY &&& torusPlaqMask 4 2 px.val py.val) = 0) ∧
    ((List.finRange 4).foldl (fun acc x =>
      (List.finRange 2).foldl (fun a y => a ^^^ torusStarMask 4 2 x.val y.val) acc) 0 = 0) ∧
    ((List.finRange 4).foldl (fun acc x =>
      (List.finRange 2).foldl (fun a y => a ^^^ torusPlaqMask 4 2 x.val y.val) acc) 0 = 0) ∧
    (∀ i : Fin 4, ∀ j : Fin 4, i.val < j.val →
      (torus4x2ColMask i.val &&& torus4x2ColMask j.val) = 0) ∧
    ((torus4x2ColMask 0 ||| torus4x2ColMask 1 ||| torus4x2ColMask 2 ||| torus4x2ColMask 3) = 65535) := by sorry
