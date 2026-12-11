-- Prove2me | Theorems.hex_e0.hex_7a.Thm_Casey2026_lemma2
-- name    : Casey2026.lemma2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:50:17.783942+00:00
-- url     : https://prove2.me/theorems/e07ad693-4285-5459-8e8d-250f0e6199e7
-- title:
--   Lemma 2: EJR+ and EJR+ via payment systems are equivalent
-- statement:
--   A committee satisfies EJR+ (Definition 3) if and only if for each $\ell\in[1,k]$ some payment system supporting it has $\delta_c(\ell)<n/k$ for all $c\notin W$ (Definition 4).
-- source:
--   M. M. Casey, Two Paths to Core+, arXiv:2612.06283v1 (2026), Lemma 2

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

namespace Casey2026

theorem lemma2 {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] (E : Election V C) (W : Finset C) : EJRPlus E W ↔ EJRPlusPay E W := by sorry

end Casey2026
