-- Prove2me | Theorems.hex_f7.hex_2c.Thm_Erdos910_Rudin_Chains_exists_avoid
-- name    : Erdos910.Rudin.Chains.exists_avoid
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:53.659506+00:00
-- url     : https://prove2.me/theorems/f72cd8e4-7909-513d-8908-c8da4d8bbea0
-- title:
--   Pieces can avoid finitely many heights
-- statement:
--   The *chart* of a block of links $[a, b]$ of stage $s$ describes how stage $s + d$ passes over $[a, b]$: as finitely many *pieces* (`pieces`), each a block of links $[c, e]$ of stage $s + d$ with an affine map $(x, y) \mapsto (\alpha + \sigma x / P,\ \beta + \sigma y / P)$, $\sigma = \pm 1$, into the coordinates of stage $s$ (`Piece`, `hor`, `hgt`). The set of heights a piece covers is $J$. Let $[a, b]$ be a block of links inside a run of stage $s$ and $F$ a finite set of reals. Then below every piece $pc$ there is a piece $pc'$ at some depth with
--   $$J(pc') \subseteq J(pc) \quad\text{and}\quad J(pc') \cap F = \emptyset.$$
--
--   _Role:_ used to choose sections avoiding finitely many horizontal arcs.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Chart.lean#L657-L673

import Mathlib
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)
open Erdos910.Rudin.Chains.Piece
variable {S₀}

theorem Erdos910.Rudin.Chains.exists_avoid {s a b : ℕ} (hab : RunI (stages S₀ s).L (stages S₀ s).m a b) (F : Finset ℝ) :
    ∀ d, ∀ pc ∈ pieces S₀ s a b d, ∃ D, ∃ pc' ∈ pieces S₀ s a b D,
      pc'.J ⊆ pc.J ∧ Disjoint pc'.J (F : Set ℝ) := by sorry
