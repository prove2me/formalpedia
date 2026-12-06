-- Prove2me | Theorems.hex_cb.hex_1f.Thm_MW17_section7_shape_reduction
-- name    : MW17.section7_shape_reduction
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-21T18:54:33.681344+00:00
-- url     : https://prove2.me/theorems/cb1f855f-8451-4947-9cbb-85a8c8a3bb5a
-- title:
--   Section 7 reduction: a bounded simulation yields a uniform augmented family with exact constant-occupancy shape for $\mathcal T_N$
-- statement:
--   Let $M$ be a Turing machine that accepts at least one input, $t,s,B:\mathbb N\to\mathbb N$, $F$ a simulator family (one glue physics, one finite inventory $V$, finite seeds depending on the input) and $H$ a distinguished tile, such that $(F,H)$ is a bounded simulation of $M$ with time $t$, space $s$ and box size $B$ (conditions 1-2 of Theorem 1.2). Then there is a uniform augmented family $F'$ over two fresh glue labels ( `IsSection7Augmentation`: fresh glues of strength 1, an east glue added to $H$, two fresh ray tiles, seeds retagged and translated by `parityShift`) with $|V'|\le|V|+2$ such that for every accepted input $x$ with $t(|x|)\ge 2$ there exist $N$ with $N+1=\lfloor t(|x|)/2\rfloor$, the scale $m=2B(|x|)$ and a constant-occupancy decoder $R$ (empty undefined, every nonempty $m$-block decoded to the seed tile of $\mathcal T_N$) such that the represented seed has the support of the seed of $\mathcal T_N$ and the represented terminal supports of the augmented system equal the terminal supports of the flipped L $\mathcal T_N$. This is the corrected Section 7 construction (the `2B` scale, the parity translation, and the premise of one accepted input, which makes the east glue of $H$ inert; without an accepted input a counterexample exists).
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, Theorem 1.2 and its proof in Section 7; tile 142ce52f3, Tile/MW17/Thm_MW17_thm12.lean.

import Definitions.hex_6a.hex_1e.Def_MW17_shape

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

/-- Corrected Section 7 reduction.

Source: MW17 §7, with the agreed `2B` scale and parity translation repair.
Reading merge: B's uniform augmented family, A's accepted-input scope.

For every accepted selected input with prescribed time at least two, the one
uniform augmented inventory has an exact constant-occupancy representation of
`T_N`, where `N+1=floor(t/2)`. -/
theorem section7_shape_reduction
    {Q : Type w} [Inhabited Q] [DecidableEq Q]
    (M : BoundedTM.Machine Q) (t s B : ℕ → ℕ)
    {Label : Type v} [DecidableEq Label]
    (F : SimulatorFamily Label) (H : TTy Label)
    (hsim : BoundedSimulation M t s B F H)
    (haccepts : ∃ x : BoundedTM.Input, M.Accepts x) :
    ∃ F' : SimulatorFamily (Section7Label Label),
      IsSection7Augmentation F H t B F' ∧
      F'.tileSet.card ≤ F.tileSet.card + 2 ∧
      ∀ x : BoundedTM.Input, M.Accepts x → 2 ≤ t x.length →
        ∃ N : ℕ, ∃ m : ℕ+,
        ∃ R : Representation 2 2 m
          (TTy (Section7Label Label))
          (TTy (FlippedL.Label.{u} N)),
          (m : ℕ) = 2 * B x.length ∧
          N + 1 = t x.length / 2 ∧
          ConstantOccupancyDecoder R (FlippedL.seedTile.{u} N) ∧
          SeedShapeMatches (F'.system x) N m R ∧
          EquivalentTerminalShapes (F'.system x) N m R := by sorry

end MW17
