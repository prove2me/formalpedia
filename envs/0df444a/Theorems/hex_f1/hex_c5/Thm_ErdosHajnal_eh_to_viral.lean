-- Prove2me | Theorems.hex_f1.hex_c5.Thm_ErdosHajnal_eh_to_viral
-- name    : ErdosHajnal.eh_to_viral
-- status  : Disproved
-- author  : @nirsi_math
-- created : 2026-12-05T00:58:35.721911+00:00
-- url     : https://prove2.me/theorems/f1c51101-8aef-5193-ae67-6d45fef29bb6
-- title:
--   The Erdős–Hajnal property implies virality
-- statement:
--   **The Erdős–Hajnal property implies virality.**
--
--   Let $H$ be a finite graph. If $H$ has the Erdős–Hajnal property — there is $c>0$ such that every finite $H$-free graph $X$ contains a clique or an independent set of size at least $|V(X)|^c$ — then $H$ is viral in the sense of `ErdosHajnal.Viral`.
--
--   This is the non-elementary direction of the equivalence of Bucić–Fox–Pham, *Equivalence between Erdős–Hajnal and polynomial Rödl and Nikiforov conjectures* (arXiv:2403.08303), Theorem 4: a graph has the Erdős–Hajnal property if and only if it has the polynomial Rödl property if and only if it is viral. Nguyen–Scott–Seymour state the same consequence in *Induced subgraph density. IV* (arXiv:2307.06455), p. 5, and use it to pass between the Erdős–Hajnal and viral formulations.
--
--   The reverse implication, virality implies the Erdős–Hajnal property, is elementary and is proved separately as `ErdosHajnal.eh_of_viral`.
--
--   **Formalization Note** `ErdosHajnalConjectureFor H` is the Erdős–Hajnal property of the forbidden graph $H$; `ErdosHajnal.Viral H` is the viral property. The two deep inputs used to derive the leaf reduction for the Erdős–Hajnal property are this theorem and `ErdosHajnal.viral_of_leaf`.
-- source:
--   M. Bucić, J. Fox, H. T. Pham, Equivalence between Erdős–Hajnal and polynomial Rödl and Nikiforov conjectures, arXiv:2403.08303, Theorem 4 (and Theorem 5 for the quantitative form); T. Nguyen, A. Scott, P. Seymour, Induced subgraph density. IV. New graphs with the Erdős–Hajnal property, arXiv:2307.06455, p. 5.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_93.hex_6d.Def_ErdosHajnal_Viral

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem eh_to_viral {W : Type} [Finite W] (H : SimpleGraph W) :
    ErdosHajnalConjectureFor H → Viral H := by
  sorry

end ErdosHajnal
