-- Prove2me | Theorems.hex_fb.hex_3a.Thm_Casey2026_lemma7
-- name    : Casey2026.lemma7
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:51:55.547238+00:00
-- url     : https://prove2.me/theorems/fb3a7ab4-c177-514d-8a93-541b5d306fd8
-- title:
--   Lemma 7: a core-deviating group contains a BPI-heavy candidate
-- statement:
--   If $(S,T)$ is core-deviating for $W$ then some $c\in T$ has $\sum_{i\in S\cap N_c}1/(s_i+1)\ge n/k$.
-- source:
--   M. M. Casey, Two Paths to Core+, arXiv:2612.06283v1 (2026), Lemma 7

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

namespace Casey2026

theorem lemma7 {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] (E : Election V C) {W : Finset C} {S : Finset V} {T : Finset C}
    (h : IsCoreDeviating E W S T) :
    ∃ c ∈ T, quota E ≤ ∑ i ∈ approversIn E S c, (1 : ℚ) / (sat E W i + 1) := by sorry

end Casey2026
