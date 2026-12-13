-- Prove2me | Theorems.hex_ec.hex_7e.Thm_Erdos910_Rudin_IsIndecomposable_union_ne
-- name    : Erdos910.Rudin.IsIndecomposable.union_ne
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:10.521016+00:00
-- url     : https://prove2.me/theorems/ec7e7deb-ce9d-5232-9011-fc95596f1556
-- title:
--   Two meeting proper subcontinua stay proper
-- statement:
--   Let $K$ be an indecomposable continuum (not the union of two proper subcontinua) and $A, B \ne K$ subcontinua with $A \cap B \ne \emptyset$. Then $A \cup B$ is a continuum and
--   $$A \cup B \ne K.$$
--
--   _Role:_ a basic fact about indecomposable continua used for composants.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continua.lean#L90-L100

import Mathlib
import Definitions.hex_89.hex_0a.Def_Rudin_Continua

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type*} [MetricSpace E]
variable {K : Set E} {p q : E}

theorem Erdos910.Rudin.IsIndecomposable.union_ne {A B : Set E} (hK : IsIndecomposable K) (hA : IsContinuum A)
    (hB : IsContinuum B) (hAK : A ≠ K) (hBK : B ≠ K) (hAB : (A ∩ B).Nonempty) :
    IsContinuum (A ∪ B) ∧ A ∪ B ≠ K := by sorry
