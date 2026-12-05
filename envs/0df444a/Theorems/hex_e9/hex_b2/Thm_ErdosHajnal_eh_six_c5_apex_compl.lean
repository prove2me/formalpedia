-- Prove2me | Theorems.hex_e9.hex_b2.Thm_ErdosHajnal_eh_six_c5_apex_compl
-- name    : ErdosHajnal.eh_six_c5_apex_compl
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-05T01:48:35.560124+00:00
-- url     : https://prove2.me/theorems/e9b225e5-50f2-50f2-b67a-7166dc984228
-- title:
--   Erdős–Hajnal for the complement of the $5$-cycle with an adjacent-pair apex
-- statement:
--   **Erdős–Hajnal for the complement of the $5$-cycle with a vertex adjacent to two adjacent vertices.**
--
--   Let $G$ be the complement of the graph obtained from the cycle on five vertices by adding a sixth vertex adjacent to two adjacent vertices of the cycle. This is an $8$-edge graph on six vertices. The statement is that $G$ has the *Erdős–Hajnal property*: there is $c>0$ such that every finite graph containing no induced $G$ has a clique or an independent set of size at least $|V(X)|^c$.
--
--   In the language of the definition `ErdosHajnalConjectureFor`, the statement is `ErdosHajnalConjectureFor (sixGraph 4)`, where `sixGraph 4` is this graph on `Fin 6`. It is one of the six single-graph statements of the six-vertex leaf-free case of the prime Erdős–Hajnal problem.
--
--   **Formalization Note** `ErdosHajnalConjectureFor H` is the Erdős–Hajnal property of the forbidden graph $H$, and `sixGraph 4` is the $8$-edge complement on `Fin 6`.
-- source:
--   A genuine single-graph Erdős–Hajnal statement for the six-vertex remainder of the substitution reduction of N. Alon, J. Pach, J. Solymosi, Combinatorica 21 (2001), 155-170, and the leaf reduction of T. Nguyen, A. Scott, P. Seymour, arXiv:2307.06455, Theorem 1.7.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_f6.hex_41.Def_ErdosHajnal_SixGraphs

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem eh_six_c5_apex_compl : ErdosHajnalConjectureFor (sixGraph 4) := by
  sorry

end ErdosHajnal
