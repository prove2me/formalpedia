-- Prove2me | Theorems.hex_fb.hex_7c.Thm_ErdosHajnal_c5
-- name    : ErdosHajnal.c5
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T20:58:55.289691+00:00
-- url     : https://prove2.me/theorems/fb7ccc2d-5bfd-52fd-958d-d0bb36d91f6a
-- title:
--   Erdős–Hajnal for the five-cycle
-- statement:
--   The cycle on five vertices has the Erdős–Hajnal property: there exists $c>0$ such that every finite graph with no induced five-cycle has a clique or an independent set of size at least $n^{c}$. This is Theorem 1.4 of Chudnovsky–Scott–Seymour–Spirkl.
-- source:
--   M. Chudnovsky, A. Scott, P. Seymour, and S. Spirkl, Erdős–Hajnal for graphs with no 5-hole, Proc. Lond. Math. Soc. (3) 126 (2023), 997–1014, https://doi.org/10.1112/plms.12504, Theorem 1.4.

import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem c5 : ErdosHajnalConjectureFor (cycleGraph 5) := by
  sorry

end ErdosHajnal
