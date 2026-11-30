-- Prove2me | Theorems.hex_eb.hex_e5.Thm_Scott1972_ContinuousLattice_towerProj_incl_apply
-- name    : Scott1972.ContinuousLattice.towerProj_incl_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T05:46:46.301314+00:00
-- url     : https://prove2.me/theorems/ebe5aa91-d6f2-5b18-a764-8d693743aea1
-- title:
--   Continuous Lattice: tower Proj incl apply
-- statement:
--   **Scott 1972, §4 (application is preserved).** `iₙ(f(x)) = i_{n+1}(f)(iₙ(x))` for `f ∈ D_{n+1}`,
--   `x ∈ Dₙ`. The embeddings turn functional application into application one level up.
--
--   Source: https://github.com/catskillsresearch/scott1972/blob/278ba1745b6fb023fc3e9ffe53b7106ce60222c1/Scott1972/ContinuousLattice/FunctionSpaceTower.lean#L225-L228
-- source:
--   https://github.com/catskillsresearch/scott1972/blob/278ba1745b6fb023fc3e9ffe53b7106ce60222c1/Scott1972/ContinuousLattice/FunctionSpaceTower.lean#L225-L228

import Definitions.hex_7d.hex_fa.Def_Scott1972_ContinuousLattice_InverseLimits
import Mathlib.Order.Hom.Basic
import Mathlib.Topology.Homeomorph.Defs
import Definitions.hex_97.hex_12.Def_Scott1972_ContinuousLattice_FunctionSpaceTower
set_option autoImplicit true
open Scott1972 Scott1972.ContinuousLattice
universe u
attribute [instance] CLat.str
variable (D₀ : CLat.{u})
  (j₀ : IsContinuousLatticeProjection D₀.carrier (ScottMap D₀.carrier D₀.carrier))

theorem Scott1972.ContinuousLattice.towerProj_incl_apply (n : ℕ) (f : towerType D₀ (n + 1)) (x : towerType D₀ n) :
    (towerProj D₀ j₀ n).incl (f x)
      = ((towerProj D₀ j₀ (n + 1)).incl f) ((towerProj D₀ j₀ n).incl x) := by sorry
