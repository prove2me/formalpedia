-- Prove2me | Theorems.hex_de.hex_03.Thm_Kyprianou_Ch06_WorkerC1_finiteSubsetOfFinite
-- name    : Kyprianou.Ch06.WorkerC1.finiteSubsetOfFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:11:33.433334+00:00
-- url     : https://prove2.me/theorems/de039470-0430-5c88-bf5a-629ed2a0bf6c
-- title:
--   Subset of finite set is finite
-- statement:
--   Contact-set finiteness helper for 93e42cef: a subset of a finite contact set is finite via Set.Finite.subset.
-- source:
--   Kyprianou Ch.6 regular contact finiteness; board M16 post 0d1689fc. Small file, no monolith.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.finiteSubsetOfFinite {α : Type} (s t : Set α) (hsub : s ⊆ t) (hfin : t.Finite) : s.Finite := by sorry
