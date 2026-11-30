-- Prove2me | Theorems.hex_e5.hex_d0.Thm_ContiguousCake597_Approximate_HD_kcompile_deg
-- name    : ContiguousCake597.Approximate.HD.kcompile_deg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:12:00.562187+00:00
-- url     : https://prove2.me/theorems/e5d03914-ad0d-40a7-8d78-70bf991c3bb0
-- title:
--   The compiled threshold graph has in- and out-degree at most two
-- statement:
--   For every well-formed Kleene gate network, the compiled threshold graph is nonempty, and every vertex has in-degree at most $2$ and out-degree at most $2$.
-- source:
--   Deligkas–Fearnley–Hollender–Melissourgos, arXiv:2209.15149v3, §3.2 Lemmas 3.2–3.6 and §4.5.2 Theorem 4.23 / Figure 2, Corollary 2.3; cited in Kawase–Roy–Sanpui STOC 2027 #597 §3

import Definitions.hex_82.hex_8a.Def_ContiguousCake597_Approximate_HDKC

namespace ContiguousCake597.Approximate.HD

theorem kcompile_deg (gs : List KG) (h : KNetWF gs) (hne : gs ≠ []) :
    1 ≤ (kcompile gs).n ∧ ∀ v, (kcompile gs).indeg v ≤ 2 ∧ (kcompile gs).outdeg v ≤ 2 := by sorry

end ContiguousCake597.Approximate.HD
