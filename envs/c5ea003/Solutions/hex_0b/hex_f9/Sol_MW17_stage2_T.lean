-- Prove2me | solution 1 for MW17.stage2_T
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-13T08:42:13.79122+00:00
-- url     : https://prove2.me/submissions/c9ff2d3a-c702-41f2-97a7-9545f9d1010a

import Definitions.hex_04.hex_78.Def_MW17_Stage2
import Definitions.hex_be.hex_0a.Def_Tile_Geometry_Grid_r3
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Definitions.hex_e1.hex_e8.Def_MW17_defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
import Definitions.hex_e4.hex_ed.Def_Tile_ATAM_Replay_r3
import Definitions.hex_ce.hex_9b.Def_Tile_ATAM_SingletonRoot_r3
import Definitions.hex_5d.hex_07.Def_Tile_ATAM_Transitivity_r3

set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace MW17.P2MStage1Draft
open Tile Tile.ATAM Tile.Geometry Tile.Blocks MW17
universe u v
/-- A: EP supplies literal Z/C/T; arbitrary Z/C/T supplies seed-below,
finite successful paths, both windows for every supplied path/side, and seed-clear. -/
def node_A : Prop :=
  (∀ {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Representation 2 2 m (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N)))),
    Tile.Simulation.EquivalentProductions R (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N) →
    ZoneField S N m ∧ CageField S m ∧ TerminalTopField S N m) ∧
  (∀ {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (N : ℕ) (m : ℕ+),
    ZoneField S N m → CageField S m → TerminalTopField S N m →
    ∀ q, S.seed q ≠ none → q 1 < hHeight m) ∧
  (∀ {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+),
    ZoneField S N m → CageField S m → TerminalTopField S N m →
    {P : List (PTile Label) | HSuccessful S m P}.Finite ∧
    (∀ (P : List (PTile Label)), HSuccessful S m P →
      ∀ s : Side, VisibleOnEllIn S m P s →
        ∃ i j, Lemma58Pair S m P s i j ∧ Window S m P s i ∧ Window S m P s j) ∧
    (∀ x2 : ℤ, 4 * (m : ℤ) + 1 ≤ x2 → SeedClear S x2))

/-- Full-vis: every supplied successful P, visible side s and eligible pair i,j
has the native outside-zone alternative or the endpoint-aware full-visible branch. -/
def node_fullvis : Prop :=
  ∀ {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+),
    ZoneField S N m → CageField S m → TerminalTopField S N m →
    ∀ (P : List (PTile Label)), HSuccessful S m P →
    ∀ (s : Side), VisibleOnEllIn S m P s →
    ∀ (i j : ℕ), Lemma58Pair S m P s i j →
    (∃ Q : List (PTile Label), GrowsFrom S S.seedState Q ∧
      ∃ a ∈ Q, a.1 ∉ simulationZone m N) ∨
    ∃ k, (k = i ∨ k = j) ∧ ∃ D : List (PTile Label),
      EnclosingBranch S m P k D ∧
      NowhereHSuccessful m (P.take (k + 1) ++ D.dropLast) ∧
      SameVisibleGlueOnEll S m (P.take (k + 1) ++ D.dropLast) P ∧
      (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
        HSuccessful S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) →
        TurnsFrom S s (P.take (k + 1) ++ D.take (a + 1) ++ Rp)
          (P.take (k + 1) ++ D) →
        ¬ Visible (P.take (k + 1) ++ D.take (a + 1) ++ Rp) k ∨
          LowerVisibleGlueOnEll S m
            (P.take (k + 1) ++ D.take (a + 1) ++ Rp) P) ∧
      Visible (P.take (k + 1) ++ D) k

/-- Record: every successful P has the same three data values and all eight
native Record fields, including full-vis and the closed-interval seed-clear clause. -/
def node_record : Prop :=
  ∀ {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+),
    ZoneField S N m → CageField S m → TerminalTopField S N m →
    ∀ P : List (PTile Label), HSuccessful S m P →
      ∃ (s : Side) (k : ℕ) (D : List (PTile Label)), RecordFields S m P s k D

/-- T: a successful competing path with the literal matching prefix/successor,
visibility and profile-height hypotheses conflicts with the exact native Epre assembly. -/
def node_T : Prop :=
  ∀ {Label : Type v} [DecidableEq Label] {S : System 2 Label} {m : ℕ+},
    (∀ q, S.seed q ≠ none → q 1 < hHeight m) →
    ∀ {P : List (PTile Label)} (s : Side) (k : ℕ) (D : List (PTile Label)),
    RecordFields S m P s k D →
    ∀ {X : List (PTile Label)}, HSuccessful S m X →
    (∀ i, i ≤ k → tl X i = tl P i) →
    ps X (k + 1) = ps D 0 → Visible X k →
    MW17.Profile.y (ell2 S m) X 1 = MW17.Profile.y (ell2 S m) P 1 →
    ConflictsWith X (Tile.ATAM.Paths.TypedWord.asm (P.take (k + 1) ++ D.dropLast))

/-- Combination: generic in only the simulator universe; below-height seed,
finite successful paths and a complete per-path record imply a strict-low universal blocker. -/
def node_combination : Prop :=
  ∀ {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne) (m : ℕ+),
    (∀ q, S.seed q ≠ none → q 1 < hHeight m) →
    {P : List (PTile Label) | HSuccessful S m P}.Finite →
    (∀ P : List (PTile Label), HSuccessful S m P →
      ∃ (s : Side) (k : ℕ) (D : List (PTile Label)), RecordFields S m P s k D) →
    ∃ a : S.State, S.Producible a ∧
      (∀ p ∈ a.1.support, p 1 < hHeight m) ∧
      ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P a.1

section Geometry
open Tile.Geometry.Planar

/-- Geometry frontier: exactly the fifteen native path/polygon/pump TYPEs,
with original data and universal hypotheses; one conjunctive node, no new Jordan premise. -/
def node_geometry15 : Prop :=
  (∀ {d : ℕ} (P : LatticePath d) {s : ℕ}, s + 1 < P.vertices.length →
    Adjacent (P.vertexAt s) (P.vertexAt (s + 1))) ∧
  (∀ {d : ℕ} (P : LatticePath d) {s : ℕ}, s + 1 < P.vertices.length →
    (P.vertexAt s, P.vertexAt (s + 1)) ∈ P.bonds) ∧
  (∀ {d : ℕ} (P : LatticePath d) {s : ℕ} (hs : s < P.vertices.length),
    P.vertexAt s = P.vertices[s]) ∧
  (∀ {d : ℕ} (P : LatticePath d) {s t : ℕ},
    s < P.vertices.length → t < P.vertices.length →
    P.vertexAt s = P.vertexAt t → s = t) ∧
  (∀ D : PumpPolygonData, ∀ w ≤ D.K, D.Y + 2 ≤ (D.q w) 1) ∧
  (∀ (D : PumpPolygonData) {t : ℕ}, t < D.j →
    ((D.P.vertexAt (t + 1)) 0 = (D.P.vertexAt t) 0 + 1 ∧
      (D.P.vertexAt (t + 1)) 1 = (D.P.vertexAt t) 1) →
    VisibleFrom (pathObstacles D.P) Tile.Geometry.Planar.south
      (D.P.vertexAt t) (D.P.vertexAt (t + 1)) →
    (D.P.vertexAt t) 0 < D.xj →
    ∀ {k : ℕ}, D.j + 1 ≤ k → k + 1 ≤ D.K →
    ∀ {r : ℤ}, HorizontalAt (D.q k, D.q (k + 1)) ((D.P.vertexAt t) 0) r →
    r < (D.P.vertexAt t) 1 →
    ∃ b, D.j + 1 ≤ b ∧ b < k ∧
      HorizontalAt (D.q b, D.q (b + 1)) D.xj ((D.q b) 1) ∧
      D.Y < (D.q b) 1 ∧ (D.q b) 1 < D.yj ∧
      D.polygon.Visits (D.tailPt (4 * (b - (D.j + 1)) + 2)) ∧
      ∀ M < 4 * (b - (D.j + 1)) + 2,
        ¬D.polygon.Visits (D.tailPt M) ∧ D.polygon.vertexParity (D.tailPt M) = 0) ∧
  (∀ (D : PumpPolygonData) (w : ℕ), Adjacent (D.q w) (D.q (w + 1))) ∧
  (∀ (D : PumpPolygonData) {t : ℕ}, t < D.j →
    ((D.P.vertexAt (t + 1)) 0 = (D.P.vertexAt t) 0 + 1 ∧
      (D.P.vertexAt (t + 1)) 1 = (D.P.vertexAt t) 1) →
    VisibleFrom (pathObstacles D.P) Tile.Geometry.Planar.south
      (D.P.vertexAt t) (D.P.vertexAt (t + 1)) →
    (D.P.vertexAt t) 0 < D.xj → ∀ {h : ℤ}, 4 * D.Y < h →
    h < 4 * (D.P.vertexAt t) 1 →
    D.polygon.vertexParity (4 * (D.P.vertexAt t) 0 + 2, h) = 1) ∧
  (∀ (D : PumpPolygonData) {k : ℕ}, D.j + 1 ≤ k → ∀ {c r : ℤ},
    HorizontalAt (D.q k, D.q (k + 1)) c r →
    D.tailPt (4 * (k - (D.j + 1)) + 2) = (4 * c + 2, 4 * r)) ∧
  (∀ (q : ℕ → Position 2) (K : ℕ), ∃ Y : ℤ, ∀ w ≤ K, Y + 2 ≤ (q w) 1) ∧
  (∀ (P : LatticePath 2) (j : ℕ),
    ∃ a ≤ j, ∀ s ≤ j, (P.vertexAt a) 0 ≤ (P.vertexAt s) 0) ∧
  (∀ {P : LatticePath 2} {e : AxisSign} {s : ℕ}, Tile.MW17.SignedAt P e s →
    HorizontalAt (P.vertexAt s, P.vertexAt (s + 1))
      (Tile.MW17.bondColumn P e s) ((P.vertexAt s) 1)) ∧
  (∀ (P : LatticePath 2) {i j : ℕ}, i < j → ∀ {q : ℕ → Position 2},
    (∀ w ≤ j, q w = P.vertexAt w) →
    (∀ w, i ≤ w → q (w + (j - i)) =
      Position.translate (P.vertexAt j - P.vertexAt i) (q w)) →
    j < P.vertices.length → ∀ w : ℕ, Adjacent (q w) (q (w + 1))) ∧
  (∀ (P : LatticePath 2) (e : AxisSign) {i j : ℕ}, i < j →
    j + 1 < P.vertices.length →
    Tile.MW17.SignedAt P e i → Tile.MW17.SignedAt P e j →
    Tile.MW17.VisibleAt P j →
    ∀ q : ℕ → Position 2, (∀ w ≤ j, q w = P.vertexAt w) →
    (∀ w, i ≤ w → q (w + (j - i)) =
      Position.translate (P.vertexAt j - P.vertexAt i) (q w)) →
    ∀ {K : ℕ}, j + 1 ≤ K →
    VisibleFrom (Tile.MW17.pumpObstacles q K) Tile.Geometry.Planar.south
      (P.vertexAt i) (P.vertexAt (i + 1)) →
    q j = P.vertexAt j ∧ q (j + 1) = P.vertexAt (j + 1) ∧
      (P.vertexAt j, P.vertexAt (j + 1)) ∈ Tile.MW17.pumpObstacles q K ∧
      VisibleFrom (Tile.MW17.pumpObstacles q K) Tile.Geometry.Planar.south
        (P.vertexAt j) (P.vertexAt (j + 1))) ∧
  (∀ (P : LatticePath 2) (e : AxisSign) {i j : ℕ}, i < j →
    j + 1 < P.vertices.length →
    Tile.MW17.SignedAt P e i → Tile.MW17.SignedAt P e j →
    Tile.MW17.VisibleAt P i → Tile.MW17.VisibleAt P j →
    0 < e.coefficient * ((P.vertexAt j) 0 - (P.vertexAt i) 0) →
    ∀ q : ℕ → Position 2, (∀ w ≤ j, q w = P.vertexAt w) →
    (∀ w, i ≤ w → q (w + (j - i)) =
      Position.translate (P.vertexAt j - P.vertexAt i) (q w)) →
    ∀ {K : ℕ}, j ≤ K →
    (∀ a ≤ K, ∀ b ≤ K, q a = q b → a = b) →
    ∀ {t : ℕ}, t < j → Tile.MW17.SignedAt P e t → Tile.MW17.VisibleAt P t →
    e.coefficient * (P.vertexAt t) 0 < e.coefficient * (P.vertexAt j) 0 →
    VisibleFrom (Tile.MW17.pumpObstacles q K) Tile.Geometry.Planar.south
      (P.vertexAt t) (P.vertexAt (t + 1)))

end Geometry
end MW17.P2MStage1Draft

/- Original source header (imports hoisted; attribution retained):
import Definitions.Def_Tile_Geometry_Grid_r3
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
-/
/- Source Tile.Geometry.Planar.Lattice; source SHA256 ffdd075c722a5bc571622e2c14212983995cd91d63f7550025bc0a1f8b46a3db -/
section
set_option autoImplicit false


/-!
# The common 4× planar microgrid

Plan §7.2 row `Geometry/Planar/Lattice` (decision D9, resolved 3–0 in v7) fixes one
integer lattice on which every planar curve of the MW17/MRW20 geometry is a lattice walk:
the tile at `(x, y)` sits at the microgrid point `(4x, 4y)`, the midpoint of its bond with
the east neighbour at `(4x + 2, 4y)`, and a quarter offset is one microgrid unit.  The
older doubled lattice (tile `(2x, 2y)`) embeds by doubling.

This module contains definitions and incidence adapters only.  It states no Jordan,
separation or contact conclusion; finite parity lives in `Geometry/Planar/CycleParity`.

Microgrid points are pairs `ℤ × ℤ` rather than `Position 2`, so that coordinate facts are
plain linear arithmetic.  `Point.ofPosition` and `unitStep_ofPosition_iff` connect them to
the project's tile positions and `Geometry.Adjacent`.

## Exported declarations (plan §7.10 row `Geometry/Planar/Lattice`; consumers VIS0, GEO*)

* `Tile.Geometry.Planar.Point` — microgrid point (D9 lattice carrier).
* `Tile.Geometry.Planar.Point.ofPosition`, `Tile.Geometry.Planar.Point.ofPosition_injective`
  — adapter from tile positions.
* `Tile.Geometry.Planar.UnitStep`, `Tile.Geometry.Planar.UnitStep.symm`,
  `Tile.Geometry.Planar.UnitStep.irrefl`, `Tile.Geometry.Planar.UnitStep.ne` —
  nearest-neighbour microgrid step.
* `Tile.Geometry.Planar.unitStep_ofPosition_iff` — incidence adapter: `UnitStep` on
  `ofPosition` images is exactly `Geometry.Adjacent`.
* `Tile.Geometry.Planar.stepVector`, `Tile.Geometry.Planar.unitStep_add_stepVector` —
  a tile direction as a unit microgrid vector.
* `Tile.Geometry.Planar.scale4Position` — tile `(x, y)` ↦ `(4x, 4y)`.
* `Tile.Geometry.Planar.scale4Midpoint` — bond midpoint, `(2(x+x'), 2(y+y'))`.
* `Tile.Geometry.Planar.quarterOffset` — one microgrid unit in a tile direction.
* `Tile.Geometry.Planar.scale2Position`, `Tile.Geometry.Planar.scale2Midpoint`,
  `Tile.Geometry.Planar.doubleToScale4`, `Tile.Geometry.Planar.doubleToScale4_scale2Position`,
  `Tile.Geometry.Planar.doubleToScale4_scale2Midpoint` — the 2× lattice embeds by doubling.
* `Tile.Geometry.Planar.scale4Position_injective`, `Tile.Geometry.Planar.scale4Midpoint_comm`.
* `Tile.Geometry.Planar.scale4Segment` with `scale4Segment_zero`, `scale4Segment_one`,
  `scale4Segment_two`, `scale4Segment_four`, `scale4Segment_unitStep` — the four-step
  microgrid segment realizing one tile bond (incidence adapter).
* `Tile.Geometry.Planar.IsTilePoint`, `Tile.Geometry.Planar.isTilePoint_iff`,
  `Tile.Geometry.Planar.scale4Midpoint_not_isTilePoint`,
  `Tile.Geometry.Planar.quarterOffset_not_isTilePoint`,
  `Tile.Geometry.Planar.quarterOffset_ne_scale4Midpoint` — residue separation of tile
  points, bond midpoints and quarter offsets (incidence adapters).
-/

namespace Tile
namespace Geometry
namespace Planar



namespace Point






theorem ofPosition_injective : Function.Injective ofPosition := by
  intro p q h
  have h0 : p 0 = q 0 := congrArg Prod.fst h
  have h1 : p 1 = q 1 := congrArg Prod.snd h
  funext i
  fin_cases i
  · exact h0
  · exact h1

end Point



instance (p q : Point) : Decidable (UnitStep p q) := by
  unfold UnitStep; infer_instance

namespace UnitStep







end UnitStep





















































end Planar
end Geometry
end Tile








end

/- Original source header (imports hoisted; attribution retained):
import Tile.Geometry.Planar.Lattice
import Tile.Geometry.WalkConstancy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
-/
/- Source Tile.Geometry.Planar.CycleParity; source SHA256 57b3ae197e44473df4978a9153b67dba37491b91bdf93f3203c4481d166dd03d -/
section
set_option autoImplicit false


/-!
# Finite closed-walk parity on the planar microgrid (GEO1, GEO2)

Plan node **GEO1** (PLAN v9 line 1615; §7.10 row `Geometry/Planar/CycleParity`,
declaration `closedWalk_parity`).  Paper proof: P r06 D4.3, accepting F r02 D9; the
closed-walk-with-multiplicity form of D r07 C1.4 and P r07 C2.5; the K3 probe text of
F r08 E.3 / D r08 E with the P r09 E3 additions (an immediate retrace contributes zero
modulo two; a simple square has the expected interior and exterior parity).

Let `c` be a finite closed nearest-neighbour walk on the microgrid `ℤ × ℤ`.  For the dual
cell `(a, b)`, whose centre is `(a + 1/2, b + 1/2)`, its *parity* `π(a, b) ∈ ZMod 2` is the
number, modulo two and **counted with traversal multiplicity**, of steps of `c` along a
horizontal edge `(a, y)`–`(a + 1, y)` with `y ≤ b`, i.e. of crossings of the downward ray
from the cell centre.  The proved facts are purely finite:

1. every vertex cut (any Boolean side predicate) is crossed an even number of times;
2. two neighbouring dual cells differ in parity by the traversal multiplicity, modulo two,
   of their common primal edge;
3. the four dual cells at a vertex not visited by `c` have equal parity, so the induced
   vertex parity is constant along every lattice walk avoiding `c`;
4. every dual cell whose centre lies outside an axis-parallel box containing `c` has
   parity zero (the above-box case uses the full vertical-line even cut).

"Edge on the walk" in (2) means odd traversal multiplicity: a two-step backtrack traverses
an edge but changes no parity (`backtrack_membership_counterexample`).  For a simple cycle
the multiplicity is at most one, so (2) becomes ordinary edge membership
(`simpleCycle_parity_north_ne_iff`, `simpleCycle_parity_east_ne_iff`).  Nothing here is a
Jordan or two-component theorem, and no contact or orientation conclusion is drawn.

## Exported declarations

GEO1 (plan node GEO1, §7.10 `closedWalk_parity`):
* `Tile.Geometry.Planar.closedWalk_parity` — the bundled GEO1 statement (1)–(4).
* `Tile.Geometry.Planar.ClosedWalk.cutCount_even` — GEO1 even cuts.
* `Tile.Geometry.Planar.ClosedWalk.parity_north`,
  `Tile.Geometry.Planar.ClosedWalk.parity_east` — GEO1 local difference by multiplicity.
* `Tile.Geometry.Planar.ClosedWalk.parity_around_of_not_visits`,
  `Tile.Geometry.Planar.ClosedWalk.vertexParity_eq_of_unitStep`,
  `Tile.Geometry.Planar.ClosedWalk.vertexParity_eq_of_avoiding` — GEO1 off-walk constancy.
* `Tile.Geometry.Planar.ClosedWalk.parity_eq_zero_of_cellOutside`,
  `Tile.Geometry.Planar.ClosedWalk.exists_box` — GEO1 exterior zero.
* `Tile.Geometry.Planar.ClosedWalk.multiplicity_le_one`,
  `Tile.Geometry.Planar.ClosedWalk.cast_multiplicity_eq_one_iff`,
  `Tile.Geometry.Planar.ClosedWalk.simpleCycle_parity_north_ne_iff`,
  `Tile.Geometry.Planar.ClosedWalk.simpleCycle_parity_east_ne_iff` — GEO1 simple-cycle
  membership corollary.
* `Tile.Geometry.Planar.ClosedWalk.backtrack_membership_counterexample`,
  `Tile.Geometry.Planar.ClosedWalk.parity_append`,
  `Tile.Geometry.Planar.ClosedWalk.parity_append_backtrack` — GEO1 / K3 multiplicity probe
  (immediate retrace contributes zero modulo two).
* `Tile.Geometry.Planar.ClosedWalk.unitSquare_interior_exterior` — GEO1 / K3 simple-square
  specialization.

GEO2 (plan node GEO2, §7.10 `simpleCycle_sideParity`; paper P r02 E5, F r03 §C.4,
P r06 D4.3 item 5, D r07 C1.4 scope: simple-cycle local side parity only):
* `Tile.Geometry.Planar.simpleCycle_sideParity` — the bundled GEO2 statement: the right and
  left cells of every step differ in parity; left-side and right-side parity are constant
  around the cycle.
* `Tile.Geometry.Planar.ClosedWalk.leftCell_parity_eq_of_turn` — straight/left/right
  vertex consistency, the local GEO2 lemma.
* `Tile.Geometry.Planar.ClosedWalk.IsSimple.no_backtrack`,
  `Tile.Geometry.Planar.ClosedWalk.IsSimple.incident`,
  `Tile.Geometry.Planar.ClosedWalk.IsSimple.leftCell_parity_succ`,
  `Tile.Geometry.Planar.ClosedWalk.IsSimple.rightCell_parity`,
  `Tile.Geometry.Planar.ClosedWalk.IsSimple.leftCell_parity_const` — GEO2 steps.
* `Tile.Geometry.Planar.ClosedWalk.unitSquare_leftCell_parity` — GEO2 non-vacuity witness
  (left side of the counterclockwise unit square is its interior, parity one).
* `Tile.Geometry.Planar.leftCell`, `Tile.Geometry.Planar.rightCell` and their evaluations
  `leftCell_east`, `leftCell_west`, `leftCell_north`, `leftCell_south`, `leftCell_from_west`,
  `leftCell_from_east`, `leftCell_from_south`, `leftCell_from_north`, `rightCell_east`,
  `rightCell_west`, `rightCell_north`, `rightCell_south` (GEO2 definitions).

Supporting definitions and lemmas (GEO1): `Tile.Geometry.Planar.ind`, `ind_add_self`,
`ind_congr`, `Tile.Geometry.Planar.gridGraph`, `Tile.Geometry.Planar.UnitEdge` (`base`,
`tip`, `Traverses`, `traverses_comm`, `exists_traverses`), `Tile.Geometry.Planar.Cell`
(`north`, `east`, `northEdge`, `eastEdge`), `Tile.Geometry.Planar.RayCross`,
`Tile.Geometry.Planar.rayCross_iff`, `ind_rayCross_comm`, `ind_rayCross_north`,
`Tile.Geometry.Planar.StripIn`, `ind_rayCross_east`, `ind_rayCross_above`,
`Tile.Geometry.Planar.Box` (`Contains`, `CellOutside`), `Tile.Geometry.Planar.ClosedWalk`
(`Visits`, `stepSum`, `multiplicity`, `OnWalk`, `crossingCount`, `parity`, `vertexParity`,
`cutCount`, `InBox`, `IsSimple`, `cast_card_eq_stepSum`, `parity_eq_stepSum`,
`cast_multiplicity_eq_stepSum`, `stepSum_congr`, `stepSum_add`, `stepSum_ind_add_ind`,
`multiplicity_eq_zero_of_not_visits`, `parity_east_of_not_visits`,
`parity_north_of_not_visits`, `onWalk_iff_pos`, `backtrack`, `backtrack_vertex_zero`,
`backtrack_parity`, `appendVertex`, `appendVertex_left`, `appendVertex_right`, `append`,
`stepSum_append`, `unitSquare`, `unitSquare_isSimple`).

Reuse (plan D13): the avoiding-walk constancy is obtained from
`Tile.Geometry.value_eq_end_of_walk` (`Geometry/WalkConstancy`) after the local invariance
`vertexParity_eq_of_unitStep` has been proved.
-/

namespace Tile
namespace Geometry
namespace Planar

open Finset

/-- The indicator of a decidable proposition in `ZMod 2`. -/
def ind (P : Prop) [Decidable P] : ZMod 2 := if P then 1 else 0



theorem ind_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : ind P = ind Q := by
  unfold ind; split_ifs <;> simp_all



private theorem zmod2_add_ne_self_iff (a m : ZMod 2) : a + m ≠ a ↔ m = 1 := by
  revert a m; decide



/-- A primal unit edge of the microgrid: `horizontal b` joins `b` and `b + (1, 0)`,
`vertical b` joins `b` and `b + (0, 1)`. -/
inductive UnitEdge
  | horizontal (base : Point)
  | vertical (base : Point)
  deriving DecidableEq

namespace UnitEdge

/-- The lower-left endpoint. -/
def base : UnitEdge → Point
  | horizontal b => b
  | vertical b => b

/-- The other endpoint. -/
def tip : UnitEdge → Point
  | horizontal b => (b.1 + 1, b.2)
  | vertical b => (b.1, b.2 + 1)

/-- A step `p → q` runs along the edge, in either direction. -/
def Traverses (e : UnitEdge) (p q : Point) : Prop :=
  (p = e.base ∧ q = e.tip) ∨ (p = e.tip ∧ q = e.base)

instance (e : UnitEdge) (p q : Point) : Decidable (e.Traverses p q) := by
  unfold Traverses; infer_instance





end UnitEdge



/-- The dual cell above. -/
def Cell.north (c : Cell) : Cell := (c.1, c.2 + 1)

/-- The dual cell to the right. -/
def Cell.east (c : Cell) : Cell := (c.1 + 1, c.2)

/-- The primal edge separating `c` from `c.north`. -/
def Cell.northEdge (c : Cell) : UnitEdge := .horizontal (c.1, c.2 + 1)

/-- The primal edge separating `c` from `c.east`. -/
def Cell.eastEdge (c : Cell) : UnitEdge := .vertical (c.1 + 1, c.2)









/-- Per-step form of the vertical local difference. -/
theorem ind_rayCross_north (c : Cell) (p q : Point) :
    ind (RayCross c.north p q) = ind (RayCross c p q) + ind (c.northEdge.Traverses p q) := by
  obtain ⟨a, b⟩ := c
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  unfold ind
  by_cases h1 : RayCross (Cell.north (a, b)) (x, y) (x', y') <;>
  by_cases h2 : RayCross (a, b) (x, y) (x', y') <;>
  by_cases h3 : (Cell.northEdge (a, b)).Traverses (x, y) (x', y') <;>
  simp only [h1, h2, h3, ↓reduceIte] <;>
  first
    | decide
    | (exfalso
       simp only [RayCross, Cell.north, Cell.northEdge, UnitEdge.Traverses, UnitEdge.base,
         UnitEdge.tip, Prod.mk.injEq] at h1 h2 h3
       omega)

/-- Membership in the half-column `{(c.1 + 1, y) | y ≤ c.2}` below the east neighbour. -/
def StripIn (c : Cell) (r : Point) : Prop := r.1 = c.1 + 1 ∧ r.2 ≤ c.2

instance (c : Cell) (r : Point) : Decidable (StripIn c r) := by
  unfold StripIn; infer_instance

/-- Per-step form of the horizontal local difference: the extra term is the cut indicator
of the half-column `{(c.1 + 1, y) | y ≤ c.2}`. -/
theorem ind_rayCross_east (c : Cell) {p q : Point} (h : UnitStep p q) :
    ind (RayCross c.east p q) = ind (RayCross c p q) + ind (c.eastEdge.Traverses p q) +
      (ind (StripIn c p) + ind (StripIn c q)) := by
  obtain ⟨a, b⟩ := c
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only [UnitStep] at h
  unfold ind
  by_cases h1 : RayCross (Cell.east (a, b)) (x, y) (x', y') <;>
  by_cases h2 : RayCross (a, b) (x, y) (x', y') <;>
  by_cases h3 : (Cell.eastEdge (a, b)).Traverses (x, y) (x', y') <;>
  by_cases h4 : StripIn (a, b) (x, y) <;>
  by_cases h5 : StripIn (a, b) (x', y') <;>
  simp only [h1, h2, h3, h4, h5, ↓reduceIte] <;>
  first
    | decide
    | (exfalso
       simp only [RayCross, Cell.east, Cell.eastEdge, UnitEdge.Traverses, UnitEdge.base,
         UnitEdge.tip, StripIn, Prod.mk.injEq] at h1 h2 h3 h4 h5
       omega)

/-- Per-step form of the above-box case: below the cell's height a ray crossing is a
crossing of the full vertical line `x = c.1 + 1/2`. -/
theorem ind_rayCross_above (c : Cell) {p q : Point} (h : UnitStep p q) (hp : p.2 ≤ c.2) :
    ind (RayCross c p q) = ind (p.1 ≤ c.1) + ind (q.1 ≤ c.1) := by
  obtain ⟨a, b⟩ := c
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only [UnitStep] at h
  simp only at hp
  unfold ind
  by_cases h1 : RayCross (a, b) (x, y) (x', y') <;>
  by_cases h2 : x ≤ a <;>
  by_cases h3 : x' ≤ a <;>
  simp only [h1, h2, h3, ↓reduceIte] <;>
  first
    | decide
    | (exfalso
       simp only [RayCross] at h1
       omega)

/-- An axis-parallel closed box `[xmin, xmax] × [ymin, ymax]`. -/
structure Box where
  xmin : ℤ
  xmax : ℤ
  ymin : ℤ
  ymax : ℤ

/-- The box contains a lattice point. -/
def Box.Contains (b : Box) (p : Point) : Prop :=
  b.xmin ≤ p.1 ∧ p.1 ≤ b.xmax ∧ b.ymin ≤ p.2 ∧ p.2 ≤ b.ymax

instance (b : Box) (p : Point) : Decidable (b.Contains p) := by
  unfold Box.Contains; infer_instance

/-- The centre `(c.1 + 1/2, c.2 + 1/2)` of the dual cell lies outside the box. -/
def Box.CellOutside (b : Box) (c : Cell) : Prop :=
  c.1 < b.xmin ∨ b.xmax ≤ c.1 ∨ c.2 < b.ymin ∨ b.ymax ≤ c.2



namespace ClosedWalk

variable (w : ClosedWalk)



/-- Sum over the steps of the walk of a per-step value. -/
def stepSum (F : Point → Point → ZMod 2) : ZMod 2 :=
  ∑ i ∈ range w.length, F (w.vertex i) (w.vertex (i + 1))

/-- Traversal multiplicity of an edge: the number of steps along it, either direction. -/
def multiplicity (e : UnitEdge) : ℕ :=
  #{i ∈ range w.length | e.Traverses (w.vertex i) (w.vertex (i + 1))}

/-- Plain membership of an edge in the walk (traversed at least once). -/
def OnWalk (e : UnitEdge) : Prop := ∃ i < w.length, e.Traverses (w.vertex i) (w.vertex (i + 1))









/-- The walk lies in the box. -/
def InBox (b : Box) : Prop := ∀ i ≤ w.length, b.Contains (w.vertex i)

/-- A simple cycle: at least three steps and no repeated vertex before closing. -/
def IsSimple : Prop :=
  3 ≤ w.length ∧ ∀ i < w.length, ∀ j < w.length, w.vertex i = w.vertex j → i = j

theorem cast_card_eq_stepSum (P : Point → Point → Prop) [∀ p q, Decidable (P p q)] :
    ((#{i ∈ range w.length | P (w.vertex i) (w.vertex (i + 1))} : ℕ) : ZMod 2) =
      w.stepSum (fun p q => ind (P p q)) := by
  rw [natCast_card_filter]; rfl

theorem parity_eq_stepSum (c : Cell) :
    w.parity c = w.stepSum (fun p q => ind (RayCross c p q)) :=
  w.cast_card_eq_stepSum (fun p q => RayCross c p q)

theorem cast_multiplicity_eq_stepSum (e : UnitEdge) :
    (w.multiplicity e : ZMod 2) = w.stepSum (fun p q => ind (e.Traverses p q)) :=
  w.cast_card_eq_stepSum (fun p q => e.Traverses p q)

theorem stepSum_congr {F G : Point → Point → ZMod 2}
    (h : ∀ i < w.length, F (w.vertex i) (w.vertex (i + 1)) = G (w.vertex i) (w.vertex (i + 1))) :
    w.stepSum F = w.stepSum G :=
  Finset.sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem stepSum_add (F G : Point → Point → ZMod 2) :
    w.stepSum (fun p q => F p q + G p q) = w.stepSum F + w.stepSum G :=
  Finset.sum_add_distrib

/-- Telescoping: the endpoint indicators of a closed walk sum to zero modulo two. -/
theorem stepSum_ind_add_ind (A : Point → Prop) [DecidablePred A] :
    w.stepSum (fun p q => ind (A p) + ind (A q)) = 0 := by
  have h : ∀ i, ind (A (w.vertex i)) + ind (A (w.vertex (i + 1))) =
      ind (A (w.vertex (i + 1))) - ind (A (w.vertex i)) := by
    intro i; unfold ind; split_ifs <;> decide
  calc w.stepSum (fun p q => ind (A p) + ind (A q))
      = ∑ i ∈ range w.length, ((fun k => ind (A (w.vertex k))) (i + 1) -
          (fun k => ind (A (w.vertex k))) i) := Finset.sum_congr rfl fun i _ => h i
    _ = ind (A (w.vertex w.length)) - ind (A (w.vertex 0)) := Finset.sum_range_sub _ _
    _ = 0 := by rw [w.closed, sub_self]



/-- **GEO1, local difference (vertical neighbours).** -/
theorem parity_north (c : Cell) :
    w.parity c.north = w.parity c + w.multiplicity c.northEdge := by
  rw [w.parity_eq_stepSum c.north, w.parity_eq_stepSum c, w.cast_multiplicity_eq_stepSum,
    ← stepSum_add]
  exact w.stepSum_congr fun i _ => ind_rayCross_north c _ _

/-- **GEO1, local difference (horizontal neighbours).** Uses the even cut of the
half-column `{(c.1 + 1, y) | y ≤ c.2}`. -/
theorem parity_east (c : Cell) :
    w.parity c.east = w.parity c + w.multiplicity c.eastEdge := by
  rw [w.parity_eq_stepSum c.east, w.parity_eq_stepSum c, w.cast_multiplicity_eq_stepSum]
  have hz := w.stepSum_ind_add_ind (StripIn c)
  calc w.stepSum (fun p q => ind (RayCross c.east p q))
      = w.stepSum (fun p q => ind (RayCross c p q) + ind (c.eastEdge.Traverses p q) +
          (ind (StripIn c p) + ind (StripIn c q))) :=
        w.stepSum_congr fun i hi => ind_rayCross_east c (w.step i hi)
    _ = w.stepSum (fun p q => ind (RayCross c p q)) +
          w.stepSum (fun p q => ind (c.eastEdge.Traverses p q)) + 0 := by
        rw [stepSum_add, stepSum_add, ← hz]
    _ = _ := add_zero _

/-- An edge with an unvisited endpoint has multiplicity zero. -/
theorem multiplicity_eq_zero_of_not_visits {e : UnitEdge}
    (h : ¬w.Visits e.base ∨ ¬w.Visits e.tip) : w.multiplicity e = 0 := by
  unfold multiplicity
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi ht
  have hi' := mem_range.mp hi
  have v1 : w.Visits (w.vertex i) := ⟨i, hi'.le, rfl⟩
  have v2 : w.Visits (w.vertex (i + 1)) := ⟨i + 1, hi', rfl⟩
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at v1 <;> rw [h2] at v2 <;> tauto

theorem parity_east_of_not_visits (a b : ℤ)
    (h : ¬w.Visits (a + 1, b) ∨ ¬w.Visits (a + 1, b + 1)) :
    w.parity (a + 1, b) = w.parity (a, b) := by
  have := w.parity_east (a, b)
  rw [w.multiplicity_eq_zero_of_not_visits (e := Cell.eastEdge (a, b)) h, Nat.cast_zero,
    add_zero] at this
  exact this

theorem parity_north_of_not_visits (a b : ℤ)
    (h : ¬w.Visits (a, b + 1) ∨ ¬w.Visits (a + 1, b + 1)) :
    w.parity (a, b + 1) = w.parity (a, b) := by
  have := w.parity_north (a, b)
  rw [w.multiplicity_eq_zero_of_not_visits (e := Cell.northEdge (a, b)) h, Nat.cast_zero,
    add_zero] at this
  exact this

/-- **GEO1, off-walk vertices.** The four dual cells at an unvisited vertex `(a + 1, b + 1)`
have the same parity. -/
theorem parity_around_of_not_visits (a b : ℤ) (h : ¬w.Visits (a + 1, b + 1)) :
    w.parity (a, b) = w.parity (a + 1, b + 1) ∧ w.parity (a + 1, b) = w.parity (a + 1, b + 1) ∧
      w.parity (a, b + 1) = w.parity (a + 1, b + 1) := by
  have h1 := w.parity_east_of_not_visits a b (Or.inr h)
  have h2 := w.parity_north_of_not_visits a b (Or.inr h)
  have h3 := w.parity_east_of_not_visits a (b + 1) (Or.inl h)
  refine ⟨?_, ?_, ?_⟩
  · rw [h3, h2]
  · rw [h3, h2, h1]
  · rw [h3]

/-- **GEO1, local constancy.** Adjacent unvisited lattice points have equal vertex parity. -/
theorem vertexParity_eq_of_unitStep {p q : Point} (hpq : UnitStep p q) (hp : ¬w.Visits p)
    (hq : ¬w.Visits q) : w.vertexParity p = w.vertexParity q := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only [UnitStep] at hpq
  unfold vertexParity
  rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hq ⊢
  · exact (w.parity_east_of_not_visits x y (Or.inl hq)).symm
  · have := w.parity_east_of_not_visits (x - 1) y (Or.inl (by simpa using hp))
    simpa using this
  · exact (w.parity_north_of_not_visits x y (Or.inl hq)).symm
  · have := w.parity_north_of_not_visits x (y - 1) (Or.inl (by simpa using hp))
    simpa using this



/-- **GEO1, exterior zero.** A dual cell whose centre lies outside a box containing the
walk has parity zero. -/
theorem parity_eq_zero_of_cellOutside {b : Box} (hw : w.InBox b) {c : Cell}
    (hc : b.CellOutside c) : w.parity c = 0 := by
  rw [w.parity_eq_stepSum]
  rcases (show (c.1 < b.xmin ∨ b.xmax ≤ c.1 ∨ c.2 < b.ymin) ∨ b.ymax ≤ c.2 by
      unfold Box.CellOutside at hc; tauto) with hc | hc
  · -- left, right or below: no step crosses the ray
    calc w.stepSum (fun p q => ind (RayCross c p q)) = w.stepSum (fun _ _ => 0) :=
          w.stepSum_congr fun i hi => by
            have h1 := hw i hi.le
            have h2 := hw (i + 1) hi
            unfold ind
            rw [if_neg]
            intro hr
            unfold RayCross at hr
            unfold Box.Contains at h1 h2
            omega
      _ = 0 := Finset.sum_const_zero
  · -- above: the count is the full vertical-line cut, which is even
    calc w.stepSum (fun p q => ind (RayCross c p q))
        = w.stepSum (fun p q => ind (p.1 ≤ c.1) + ind (q.1 ≤ c.1)) :=
          w.stepSum_congr fun i hi => ind_rayCross_above c (w.step i hi)
            (le_trans (hw i hi.le).2.2.2 hc)
      _ = 0 := w.stepSum_ind_add_ind (fun r : Point => r.1 ≤ c.1)

/-- Every closed walk lies in some box. -/
theorem exists_box : ∃ b : Box, w.InBox b := by
  obtain ⟨R, hR⟩ : ∃ R : ℤ,
      R = ∑ i ∈ range (w.length + 1), (|(w.vertex i).1| + |(w.vertex i).2|) := ⟨_, rfl⟩
  refine ⟨⟨-R, R, -R, R⟩, fun i hi => ?_⟩
  have hle : |(w.vertex i).1| + |(w.vertex i).2| ≤ R := by
    rw [hR]
    exact Finset.single_le_sum (f := fun i => |(w.vertex i).1| + |(w.vertex i).2|)
      (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (mem_range.mpr (by omega))
  have a1 := le_abs_self (w.vertex i).1
  have a2 := neg_abs_le (w.vertex i).1
  have a3 := le_abs_self (w.vertex i).2
  have a4 := neg_abs_le (w.vertex i).2
  have a5 := abs_nonneg (w.vertex i).1
  have a6 := abs_nonneg (w.vertex i).2
  unfold Box.Contains
  simp only
  omega

/-! ### Multiplicity versus membership -/

theorem onWalk_iff_pos (e : UnitEdge) : w.OnWalk e ↔ 0 < w.multiplicity e := by
  unfold OnWalk multiplicity
  rw [Finset.card_pos]
  constructor
  · rintro ⟨i, hi, ht⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨mem_range.mpr hi, ht⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨hi, ht⟩ := Finset.mem_filter.mp hi
    exact ⟨i, mem_range.mp hi, ht⟩

/-- On a simple cycle every edge is traversed at most once. -/
theorem multiplicity_le_one (hs : w.IsSimple) (e : UnitEdge) : w.multiplicity e ≤ 1 := by
  unfold multiplicity
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  obtain ⟨hn, hinj⟩ := hs
  have succ_idx : ∀ k < w.length, ∃ k' < w.length, w.vertex (k + 1) = w.vertex k' ∧
      (k' = k + 1 ∨ (k + 1 = w.length ∧ k' = 0)) := by
    intro k hk
    by_cases hk1 : k + 1 < w.length
    · exact ⟨k + 1, hk1, rfl, Or.inl rfl⟩
    · refine ⟨0, by omega, ?_, Or.inr ⟨by omega, rfl⟩⟩
      rw [show k + 1 = w.length by omega, w.closed]
  obtain ⟨i', hi'n, hvi', hi'⟩ := succ_idx i hi.1
  obtain ⟨j', hj'n, hvj', hj'⟩ := succ_idx j hj.1
  rcases hi.2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hj.2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact hinj i hi.1 j hj.1 (a1.trans b1.symm)
  · have e1 := hinj i hi.1 j' hj'n (a1.trans (b2.symm.trans hvj'))
    have e2 := hinj i' hi'n j hj.1 (hvi'.symm.trans (a2.trans b1.symm))
    omega
  · have e1 := hinj i hi.1 j' hj'n (a1.trans (b2.symm.trans hvj'))
    have e2 := hinj i' hi'n j hj.1 (hvi'.symm.trans (a2.trans b1.symm))
    omega
  · exact hinj i hi.1 j hj.1 (a1.trans b1.symm)

/-- On a simple cycle, odd multiplicity is ordinary edge membership. -/
theorem cast_multiplicity_eq_one_iff (hs : w.IsSimple) (e : UnitEdge) :
    (w.multiplicity e : ZMod 2) = 1 ↔ w.OnWalk e := by
  rw [w.onWalk_iff_pos]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (w.multiplicity_le_one hs e) with h | h <;>
    rw [h] <;> decide

/-- **GEO1, simple-cycle corollary (vertical neighbours).** -/
theorem simpleCycle_parity_north_ne_iff (hs : w.IsSimple) (c : Cell) :
    w.parity c.north ≠ w.parity c ↔ w.OnWalk c.northEdge := by
  rw [w.parity_north, zmod2_add_ne_self_iff, w.cast_multiplicity_eq_one_iff hs]

/-- **GEO1, simple-cycle corollary (horizontal neighbours).** -/
theorem simpleCycle_parity_east_ne_iff (hs : w.IsSimple) (c : Cell) :
    w.parity c.east ≠ w.parity c ↔ w.OnWalk c.eastEdge := by
  rw [w.parity_east, zmod2_add_ne_self_iff, w.cast_multiplicity_eq_one_iff hs]





























end ClosedWalk



/-! ### GEO2: side parity along a simple cycle -/

/-- The dual cell on the left of the unit step `p → q` (sharing the step's edge). -/
def leftCell (p q : Point) : Cell :=
  if q.1 = p.1 + 1 ∧ q.2 = p.2 then (p.1, p.2)
  else if q.1 = p.1 - 1 ∧ q.2 = p.2 then (p.1 - 1, p.2 - 1)
  else if q.1 = p.1 ∧ q.2 = p.2 + 1 then (p.1 - 1, p.2)
  else (p.1, p.2 - 1)

/-- The dual cell on the right of the unit step `p → q` (sharing the step's edge). -/
def rightCell (p q : Point) : Cell :=
  if q.1 = p.1 + 1 ∧ q.2 = p.2 then (p.1, p.2 - 1)
  else if q.1 = p.1 - 1 ∧ q.2 = p.2 then (p.1 - 1, p.2)
  else if q.1 = p.1 ∧ q.2 = p.2 + 1 then (p.1, p.2)
  else (p.1 - 1, p.2 - 1)

section CellValues

variable (a b : ℤ)

theorem leftCell_east : leftCell (a, b) (a + 1, b) = (a, b) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
theorem leftCell_west : leftCell (a, b) (a - 1, b) = (a - 1, b - 1) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
theorem leftCell_north : leftCell (a, b) (a, b + 1) = (a - 1, b) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
theorem leftCell_south : leftCell (a, b) (a, b - 1) = (a, b - 1) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
theorem leftCell_from_west : leftCell (a - 1, b) (a, b) = (a - 1, b) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
theorem leftCell_from_east : leftCell (a + 1, b) (a, b) = (a, b - 1) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> first | omega | simp
theorem leftCell_from_south : leftCell (a, b - 1) (a, b) = (a - 1, b - 1) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
theorem leftCell_from_north : leftCell (a, b + 1) (a, b) = (a, b) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> first | omega | simp
theorem rightCell_east : rightCell (a, b) (a + 1, b) = (a, b - 1) := by
  unfold rightCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
theorem rightCell_west : rightCell (a, b) (a - 1, b) = (a - 1, b) := by
  unfold rightCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
theorem rightCell_north : rightCell (a, b) (a, b + 1) = (a, b) := by
  unfold rightCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
theorem rightCell_south : rightCell (a, b) (a, b - 1) = (a - 1, b - 1) := by
  unfold rightCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

end CellValues

private theorem zmod2_eq_add_one_of_ne {a b : ZMod 2} (h : a ≠ b) : a = b + 1 := by
  revert a b; decide

private theorem unitStep_to_cases {x q : Point} (h : UnitStep x q) :
    q = (x.1 + 1, x.2) ∨ q = (x.1 - 1, x.2) ∨ q = (x.1, x.2 + 1) ∨ q = (x.1, x.2 - 1) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := q
  simp only [UnitStep] at h
  simp only [Prod.mk.injEq]
  omega

private theorem unitStep_from_cases {u x : Point} (h : UnitStep u x) :
    u = (x.1 - 1, x.2) ∨ u = (x.1 + 1, x.2) ∨ u = (x.1, x.2 - 1) ∨ u = (x.1, x.2 + 1) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := u
  simp only [UnitStep] at h
  simp only [Prod.mk.injEq]
  omega

namespace ClosedWalk

variable (w : ClosedWalk)

/-- **GEO2, local turn consistency.** At a vertex `x` entered from `u` and left towards
`y ≠ u` (straight, left or right turn), if every walk edge at `x` is one of the two used
edges, the left cells of the two steps have equal parity. -/
theorem leftCell_parity_eq_of_turn {u x y : Point} (hux : UnitStep u x) (hxy : UnitStep x y)
    (hyu : y ≠ u)
    (hfree : ∀ e : UnitEdge, (e.base = x ∨ e.tip = x) → w.OnWalk e →
      e.Traverses u x ∨ e.Traverses x y) :
    w.parity (leftCell u x) = w.parity (leftCell x y) := by
  have hu := unitStep_from_cases hux
  have hy := unitStep_to_cases hxy
  obtain ⟨a, b⟩ := x
  simp only at hu hy
  have free : ∀ e : UnitEdge, (e.base = (a, b) ∨ e.tip = (a, b)) → ¬e.Traverses u (a, b) →
      ¬e.Traverses (a, b) y → (w.multiplicity e : ZMod 2) = 0 := by
    intro e he h1 h2
    have hn : ¬w.OnWalk e := fun hon => (hfree e he hon).elim h1 h2
    rw [w.onWalk_iff_pos, not_lt, Nat.le_zero] at hn
    rw [hn, Nat.cast_zero]
  have zN := free (.vertical (a, b)) (Or.inl rfl)
  have zE := free (.horizontal (a, b)) (Or.inl rfl)
  have zW := free (.horizontal (a - 1, b)) (Or.inr (by simp [UnitEdge.tip]))
  have zS := free (.vertical (a, b - 1)) (Or.inr (by simp [UnitEdge.tip]))
  have hN := w.parity_east (a - 1, b)
  have hE := w.parity_north (a, b - 1)
  have hW := w.parity_north (a - 1, b - 1)
  have hS := w.parity_east (a - 1, b - 1)
  simp only [Cell.east, Cell.north, Cell.eastEdge, Cell.northEdge, sub_add_cancel] at hN hE hW hS
  clear free hfree hux hxy
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hyu
    | (simp only [leftCell_from_west, leftCell_from_east, leftCell_from_south,
          leftCell_from_north, leftCell_east, leftCell_west, leftCell_north, leftCell_south] <;>
       (first
         | rw [zN (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega)
             (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega), add_zero] at hN
         | clear hN) <;>
       (first
         | rw [zE (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega)
             (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega), add_zero] at hE
         | clear hE) <;>
       (first
         | rw [zW (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega)
             (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega), add_zero] at hW
         | clear hW) <;>
       (first
         | rw [zS (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega)
             (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega), add_zero] at hS
         | clear hS) <;>
       (clear zN zE zW zS hyu
        generalize w.parity (a, b) = tNE at *
        generalize w.parity (a - 1, b) = tNW at *
        generalize w.parity (a - 1, b - 1) = tSW at *
        generalize w.parity (a, b - 1) = tSE at *
        subst_vars
        try rfl))

/-- On a simple cycle with `i + 1 < length` the walk does not immediately backtrack. -/
theorem IsSimple.no_backtrack {w : ClosedWalk} (hs : w.IsSimple) {i : ℕ}
    (hi : i + 1 < w.length) : w.vertex (i + 1 + 1) ≠ w.vertex i := by
  intro h
  by_cases h2 : i + 1 + 1 < w.length
  · have := hs.2 (i + 1 + 1) h2 i (by omega) h
    omega
  · have hn : i + 1 + 1 = w.length := by omega
    rw [hn, w.closed] at h
    have := hs.2 0 (by omega) i (by omega) h
    have := hs.1
    omega

/-- On a simple cycle the only walk edges at `vertex (i + 1)` are those of steps `i` and
`i + 1`. -/
theorem IsSimple.incident {w : ClosedWalk} (hs : w.IsSimple) {i : ℕ} (hi : i + 1 < w.length)
    (e : UnitEdge) (he : e.base = w.vertex (i + 1) ∨ e.tip = w.vertex (i + 1))
    (hon : w.OnWalk e) :
    e.Traverses (w.vertex i) (w.vertex (i + 1)) ∨
      e.Traverses (w.vertex (i + 1)) (w.vertex (i + 1 + 1)) := by
  obtain ⟨m, hm, ht⟩ := hon
  have hx : w.vertex (i + 1) = w.vertex m ∨ w.vertex (i + 1) = w.vertex (m + 1) := by
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with he | he <;>
      first
      | exact Or.inl (he.symm.trans h1.symm)
      | exact Or.inr (he.symm.trans h2.symm)
  rcases hx with hx | hx
  · have : i + 1 = m := hs.2 (i + 1) hi m hm hx
    subst this
    exact Or.inr ht
  · by_cases hm1 : m + 1 < w.length
    · have h1 : i + 1 = m + 1 := hs.2 (i + 1) hi (m + 1) hm1 hx
      have : m = i := by omega
      subst this
      exact Or.inl ht
    · have hn : m + 1 = w.length := by omega
      rw [hn, w.closed] at hx
      have := hs.2 (i + 1) hi 0 (by omega) hx
      omega

/-- **GEO2, propagation step.** Consecutive steps of a simple cycle have equal left-side
parity. -/
theorem IsSimple.leftCell_parity_succ {w : ClosedWalk} (hs : w.IsSimple) {i : ℕ}
    (hi : i + 1 < w.length) :
    w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) =
      w.parity (leftCell (w.vertex (i + 1)) (w.vertex (i + 1 + 1))) :=
  w.leftCell_parity_eq_of_turn (w.step i (by omega)) (w.step (i + 1) hi) (hs.no_backtrack hi)
    (fun e he hon => hs.incident hi e he hon)

private theorem parity_ne_south {w : ClosedWalk} (hs : w.IsSimple) (a b : ℤ)
    (h : w.OnWalk (.horizontal (a, b))) : w.parity (a, b - 1) ≠ w.parity (a, b) := by
  have h' := (w.simpleCycle_parity_north_ne_iff hs (a, b - 1)).mpr
    (by simp only [Cell.northEdge, sub_add_cancel]; exact h)
  simp only [Cell.north, sub_add_cancel] at h'
  exact Ne.symm h'

private theorem parity_ne_west {w : ClosedWalk} (hs : w.IsSimple) (a b : ℤ)
    (h : w.OnWalk (.vertical (a, b))) : w.parity (a - 1, b) ≠ w.parity (a, b) := by
  have h' := (w.simpleCycle_parity_east_ne_iff hs (a - 1, b)).mpr
    (by simp only [Cell.eastEdge, sub_add_cancel]; exact h)
  simp only [Cell.east, sub_add_cancel] at h'
  exact Ne.symm h'

/-- **GEO2, opposite sides.** The right and left cells of every step of a simple cycle
have opposite parity. -/
theorem IsSimple.rightCell_parity {w : ClosedWalk} (hs : w.IsSimple) {i : ℕ}
    (hi : i < w.length) :
    w.parity (rightCell (w.vertex i) (w.vertex (i + 1))) =
      w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) + 1 := by
  have hstep := w.step i hi
  have htr : ∀ e : UnitEdge, e.Traverses (w.vertex i) (w.vertex (i + 1)) → w.OnWalk e :=
    fun e he => ⟨i, hi, he⟩
  have hq := unitStep_to_cases hstep
  generalize w.vertex (i + 1) = q at *
  generalize w.vertex i = p at *
  obtain ⟨a, b⟩ := p
  simp only at hq
  apply zmod2_eq_add_one_of_ne
  rcases hq with rfl | rfl | rfl | rfl
  · rw [rightCell_east, leftCell_east]
    exact parity_ne_south hs a b (htr _ (Or.inl ⟨rfl, rfl⟩))
  · rw [rightCell_west, leftCell_west]
    exact Ne.symm (parity_ne_south hs (a - 1) b
      (htr _ (Or.inr ⟨by simp [UnitEdge.tip], rfl⟩)))
  · rw [rightCell_north, leftCell_north]
    exact Ne.symm (parity_ne_west hs a b (htr _ (Or.inl ⟨rfl, rfl⟩)))
  · rw [rightCell_south, leftCell_south]
    exact parity_ne_west hs a (b - 1) (htr _ (Or.inr ⟨by simp [UnitEdge.tip], rfl⟩))

/-- **GEO2, constancy.** Left-side parity is the same at every step of a simple cycle. -/
theorem IsSimple.leftCell_parity_const {w : ClosedWalk} (hs : w.IsSimple) :
    ∀ i < w.length, w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) =
      w.parity (leftCell (w.vertex 0) (w.vertex 1)) := by
  intro i hi
  induction i with
  | zero => rfl
  | succ k ih =>
      rw [← hs.leftCell_parity_succ (by omega : k + 1 < w.length)]
      exact ih (by omega)



end ClosedWalk



end Planar
end Geometry
end Tile












end

/- Original source header (imports hoisted; attribution retained):
import Definitions.Def_MW17_defs
import Tile.Geometry.Planar.CycleParity
-/
/- Source Lemmas.PlanarToolkit; source SHA256 92cf146da344244584db1ec6169f8c70cfbbb8f587487b1f649a28561b81ddf7 -/
section
set_option autoImplicit false


/-!
# F14: planar toolkit (ANSWER-d6/d7 §1.2 (G), (LS), (LS-half), (SR); §2 (LP))

All curves of the paper (record prefixes, seed cells, attachment edges, half-edges, segments of
the half-integer line `l`) are closed walks on the **doubled lattice**: a tile cell `p` sits at
`dbl p = (2 p₀, 2 p₁)`, the midpoint of the lattice edge `p q` at `midP p q = p + q`, and a
segment of `l` (doubled abscissa odd) between two glue midpoints is a vertical run of unit steps.
A lattice edge `v → v⁺` is the two unit steps `dbl v → midP v v⁺ → dbl v⁺`; a half-edge is one of
them.  So a "simple closed curve" of the paper is a `ClosedWalk` with `IsSimple`.

The one parity lemma is GEO1 (`Tile.Geometry.Planar.closedWalk_parity`, port of batch1) with GEO2
(`simpleCycle_sideParity`).  The side of an off-curve point `z` is its parity
`w.vertexParity z ∈ ZMod 2`; parity `0` is the unbounded side (exterior zero).

* (G)  `side_eq_of_adjacent`, `side_eq_along`: tiles joined by lattice edges whose doubled cells and
  midpoints are off the curve are on the same side (a lattice path can only cross the curve where
  a midpoint of one of its edges is on the curve).
* (LS), (LS-half) `side_of_turn`: at a vertex `z` of a simple closed walk entered from `u` and left
  towards `b`, the edge to an off-curve neighbour `m` is on the right side (same parity as the
  right cell of `z → b`) iff `m` makes a right turn: `tauP (u - z) (b - z) < tauP (u - z) (m - z)`.
  In doubled coordinates `u - z = v⁻ - v`, `b - z = v⁺ - v`, `m - z = x - v`, and `tauP` is the
  frozen `tauIndex` (`tauIndex_eq_tauP`).  (LS-half) is the same statement: the curve need only
  reach the midpoint `b` of `v v⁺`.
  `vertexParity_eq_leftCell` identifies the side of the edge with that of its off-curve midpoint.
* (SR)  `sr_east`, `sr_west`: a horizontal step whose open south ray avoids the curve has its south
  cell on the exterior (parity 0) and its north cell inside (parity 1).
* (LP)  `parity_eq_zero_of_above`, `side_eq_zero_of_high`: if every vertex of the curve is at
  doubled height `≤ 2h - 2` (height `≤ h - 1`), every tile at height `≥ h` has parity 0.

Consumers (ANSWER §16): F16 (Claim U, Lemmas T, S), F11 (VIS).
-/

namespace MW17.Planar

open Tile.Geometry.Planar Tile.Geometry.Planar.ClosedWalk

/-! ## Doubled coordinates and the turn index -/

/-- The doubled-lattice point of a tile cell. -/
def dbl (p : MW17.Pos) : Point := (2 * p 0, 2 * p 1)

/-- The doubled-lattice point of the midpoint of the lattice edge `p q`. -/
def midP (p q : MW17.Pos) : Point := (p 0 + q 0, p 1 + q 1)

theorem unitStep_dbl_midP {p q : MW17.Pos} (h : UnitStep (Point.ofPosition p) (Point.ofPosition q)) :
    UnitStep (dbl p) (midP p q) ∧ UnitStep (midP p q) (dbl q) := by
  simp only [UnitStep, Point.ofPosition_fst, Point.ofPosition_snd, dbl, midP] at h ⊢
  omega

/-- Clockwise quarter turn on points, `(x, y) ↦ (y, -x)` (frozen `rho`). -/
def rhoP (v : Point) : Point := (v.2, -v.1)

/-- Index of `x` in `τ = (ρu, ρ²u, ρ³u)` (`1, 2, 3`), `0` if absent (frozen `tauIndex`). -/
def tauP (u x : Point) : ℕ :=
  if x = rhoP u then 1 else if x = rhoP (rhoP u) then 2 else if x = rhoP (rhoP (rhoP u)) then 3
    else 0

theorem ofPosition_rho (v : MW17.Pos) : Point.ofPosition (MW17.rho v) = rhoP (Point.ofPosition v) := by
  simp [MW17.rho, rhoP, Point.ofPosition]

theorem tauIndex_eq_tauP (u x : MW17.Pos) :
    MW17.tauIndex u x = tauP (Point.ofPosition u) (Point.ofPosition x) := by
  have key : ∀ a b : MW17.Pos, a = b ↔ Point.ofPosition a = Point.ofPosition b :=
    fun a b => ⟨fun h => h ▸ rfl, fun h => Point.ofPosition_injective h⟩
  simp only [MW17.tauIndex, tauP, key x, ofPosition_rho]

/-! ## Translation of closed walks -/

theorem unitStep_add {p q : Point} (h : UnitStep p q) (t : Point) : UnitStep (p + t) (q + t) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  obtain ⟨t1, t2⟩ := t
  simp only [UnitStep, Prod.mk_add_mk] at h ⊢
  omega

/-- The walk translated by `t`. -/
def shift (w : ClosedWalk) (t : Point) : ClosedWalk where
  length := w.length
  vertex j := w.vertex j + t
  step i hi := unitStep_add (w.step i hi) t
  closed := by
    show w.vertex w.length + t = w.vertex 0 + t
    rw [w.closed]

theorem rayCross_add (c : Cell) (p q t : Point) :
    RayCross c (p + t) (q + t) ↔ RayCross (c - t) p q := by
  obtain ⟨a, b⟩ := c
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  obtain ⟨t1, t2⟩ := t
  simp only [RayCross, Prod.mk_add_mk, Prod.mk_sub_mk]
  constructor <;> intro h <;> omega

theorem parity_shift (w : ClosedWalk) (t : Point) (c : Cell) :
    (shift w t).parity c = w.parity (c - t) := by
  unfold ClosedWalk.parity ClosedWalk.crossingCount
  congr 2
  apply Finset.filter_congr
  intro j _
  exact rayCross_add c _ _ t

theorem isSimple_shift {w : ClosedWalk} (hs : w.IsSimple) (t : Point) : (shift w t).IsSimple :=
  ⟨hs.1, fun i hi j hj h => hs.2 i hi j hj (add_right_cancel h)⟩

theorem leftCell_add (p q t : Point) : leftCell (p + t) (q + t) = leftCell p q + t := by
  unfold leftCell
  simp only [Prod.fst_add, Prod.snd_add, add_left_inj]
  split_ifs <;> refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

theorem rightCell_add (p q t : Point) : rightCell (p + t) (q + t) = rightCell p q + t := by
  unfold rightCell
  simp only [Prod.fst_add, Prod.snd_add, add_left_inj]
  split_ifs <;> refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

/-! ## Multiplicities at a vertex of a simple cycle -/

open Classical in
theorem cast_mult_eq_ind (w : ClosedWalk) (hs : w.IsSimple) (e : UnitEdge) :
    (w.multiplicity e : ZMod 2) = ind (w.OnWalk e) := by
  unfold ind
  split_ifs with h
  · exact (w.cast_multiplicity_eq_one_iff hs e).mpr h
  · have h' : (w.multiplicity e : ZMod 2) ≠ 1 := fun h'' =>
      h ((w.cast_multiplicity_eq_one_iff hs e).mp h'')
    generalize (w.multiplicity e : ZMod 2) = x at h' ⊢
    revert x
    decide

theorem cast_mult_at (w : ClosedWalk) (hs : w.IsSimple) {i : ℕ} (hi : i + 1 < w.length)
    (e : UnitEdge) (he : e.base = w.vertex (i + 1) ∨ e.tip = w.vertex (i + 1)) :
    (w.multiplicity e : ZMod 2) =
      ind (e.Traverses (w.vertex i) (w.vertex (i + 1)) ∨
        e.Traverses (w.vertex (i + 1)) (w.vertex (i + 1 + 1))) := by
  classical
  rw [cast_mult_eq_ind w hs e]
  apply ind_congr
  constructor
  · exact hs.incident hi e he
  · rintro (h | h)
    · exact ⟨i, by omega, h⟩
    · exact ⟨i + 1, hi, h⟩

theorem unitStep_to_zero {p : Point} (h : UnitStep p (0, 0)) :
    p = (-1, 0) ∨ p = (1, 0) ∨ p = (0, -1) ∨ p = (0, 1) := by
  obtain ⟨a, b⟩ := p
  simp only [UnitStep, Prod.mk.injEq] at h ⊢
  omega

theorem unitStep_from_zero {q : Point} (h : UnitStep (0, 0) q) :
    q = (1, 0) ∨ q = (-1, 0) ∨ q = (0, 1) ∨ q = (0, -1) := by
  obtain ⟨a, b⟩ := q
  simp only [UnitStep, Prod.mk.injEq] at h ⊢
  omega

/-! ## (LS), (LS-half) -/

/-- (LS) at a vertex placed at the origin. -/
theorem side_of_turn_zero (w : ClosedWalk) (hs : w.IsSimple) {i : ℕ} (hi : i + 1 < w.length)
    (hz : w.vertex (i + 1) = (0, 0)) {m : Point} (hm : UnitStep (0, 0) m)
    (hmu : m ≠ w.vertex i) (hmb : m ≠ w.vertex (i + 1 + 1)) :
    w.parity (leftCell (0, 0) m) = w.parity (rightCell (0, 0) (w.vertex (i + 1 + 1))) ↔
      tauP (w.vertex i) (w.vertex (i + 1 + 1)) < tauP (w.vertex i) m := by
  have hu := w.step i (by omega)
  have hb := w.step (i + 1) hi
  have hub := hs.no_backtrack hi
  have r1 := w.parity_north (-1, -1)
  have r2 := w.parity_north (0, -1)
  have r3 := w.parity_east (-1, -1)
  have r4 := w.parity_east (-1, 0)
  rw [cast_mult_at w hs hi _ (by rw [hz]; decide)] at r1
  rw [cast_mult_at w hs hi _ (by rw [hz]; decide)] at r2
  rw [cast_mult_at w hs hi _ (by rw [hz]; decide)] at r3
  rw [cast_mult_at w hs hi _ (by rw [hz]; decide)] at r4
  rw [hz] at r1 r2 r3 r4 hu hb
  generalize w.vertex i = u at *
  generalize w.vertex (i + 1 + 1) = b at *
  rcases unitStep_to_zero hu with rfl | rfl | rfl | rfl <;>
  rcases unitStep_from_zero hb with rfl | rfl | rfl | rfl <;>
  rcases unitStep_from_zero hm with rfl | rfl | rfl | rfl <;>
  first
    | exact absurd rfl hub
    | exact absurd rfl hmu
    | exact absurd rfl hmb
    | (revert r1 r2 r3 r4
       simp only [Cell.north, Cell.east, Cell.northEdge, Cell.eastEdge]
       norm_num [leftCell, rightCell, tauP, rhoP, ind, UnitEdge.Traverses, UnitEdge.base,
         UnitEdge.tip] <;>
       (generalize w.parity (-1, -1) = A
        generalize w.parity (0, -1) = B
        generalize w.parity (-1, 0) = C
        generalize w.parity (0, 0) = D
        revert A B C D
        decide))

/-- **(LS), (LS-half).**  At the vertex `z = w.vertex (i+1)` of a simple closed walk, entered
from `u = w.vertex i` and left towards `b = w.vertex (i+2)`, a neighbour `m ∉ {u, b}` of `z` lies on
the right side of the walk (the parity of the right cell of `z → b`) iff it makes a right turn. -/
theorem side_of_turn (w : ClosedWalk) (hs : w.IsSimple) {i : ℕ} (hi : i + 1 < w.length)
    {m : Point} (hm : UnitStep (w.vertex (i + 1)) m)
    (hmu : m ≠ w.vertex i) (hmb : m ≠ w.vertex (i + 1 + 1)) :
    w.parity (leftCell (w.vertex (i + 1)) m) =
        w.parity (rightCell (w.vertex (i + 1)) (w.vertex (i + 1 + 1))) ↔
      tauP (w.vertex i - w.vertex (i + 1)) (w.vertex (i + 1 + 1) - w.vertex (i + 1)) <
        tauP (w.vertex i - w.vertex (i + 1)) (m - w.vertex (i + 1)) := by
  set z := w.vertex (i + 1) with hzdef
  have hz' : (shift w (-z)).vertex (i + 1) = (0, 0) := by
    show w.vertex (i + 1) + -z = (0, 0)
    rw [← hzdef, add_neg_cancel]
    rfl
  have hm' : UnitStep (0, 0) (m + -z) := by
    have := unitStep_add hm (-z)
    rwa [add_neg_cancel] at this
  have key := side_of_turn_zero (shift w (-z)) (isSimple_shift hs (-z)) hi hz' hm'
    (fun h => hmu (add_right_cancel h)) (fun h => hmb (add_right_cancel h))
  have h0z : ((0, 0) : Point) + z = z := zero_add z
  have eL : leftCell (0, 0) (m + -z) - -z = leftCell z m := by
    have := leftCell_add (0, 0) (m + -z) z
    rw [h0z, neg_add_cancel_right] at this
    rw [sub_neg_eq_add, ← this]
  have eR : rightCell (0, 0) (w.vertex (i + 1 + 1) + -z) - -z =
      rightCell z (w.vertex (i + 1 + 1)) := by
    have := rightCell_add (0, 0) (w.vertex (i + 1 + 1) + -z) z
    rw [h0z, neg_add_cancel_right] at this
    rw [sub_neg_eq_add, ← this]
  rw [parity_shift, parity_shift] at key
  change w.parity (leftCell (0, 0) (m + -z) - -z) =
      w.parity (rightCell (0, 0) (w.vertex (i + 1 + 1) + -z) - -z) ↔
    tauP (w.vertex i + -z) (w.vertex (i + 1 + 1) + -z) < tauP (w.vertex i + -z) (m + -z) at key
  rw [eL, eR] at key
  simpa only [sub_eq_add_neg] using key

/-! ## Off-curve points and edges -/

/-- The four dual cells at an off-walk point all have its vertex parity. -/
theorem parity_eq_vertexParity_of_corner (w : ClosedWalk) {m : Point} (hm : ¬ w.Visits m)
    {c : Cell} (h1 : c.1 = m.1 - 1 ∨ c.1 = m.1) (h2 : c.2 = m.2 - 1 ∨ c.2 = m.2) :
    w.parity c = w.vertexParity m := by
  obtain ⟨a, b⟩ := m
  obtain ⟨c1, c2⟩ := c
  simp only at h1 h2
  have hm' : ¬ w.Visits ((a - 1) + 1, (b - 1) + 1) := by simpa using hm
  obtain ⟨e1, e2, e3⟩ := w.parity_around_of_not_visits (a - 1) (b - 1) hm'
  simp only [sub_add_cancel] at e1 e2 e3
  unfold ClosedWalk.vertexParity
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact e1
  · exact e3
  · exact e2
  · rfl

theorem leftCell_corner {z m : Point} (h : UnitStep z m) :
    ((leftCell z m).1 = m.1 - 1 ∨ (leftCell z m).1 = m.1) ∧
      ((leftCell z m).2 = m.2 - 1 ∨ (leftCell z m).2 = m.2) := by
  obtain ⟨x, y⟩ := z
  obtain ⟨a, b⟩ := m
  simp only [UnitStep] at h
  unfold leftCell
  split_ifs <;> simp only <;> omega

/-- The side of the edge `z → m` (its left cell) is the side of its off-walk end `m`. -/
theorem vertexParity_eq_leftCell (w : ClosedWalk) {z m : Point} (h : UnitStep z m)
    (hm : ¬ w.Visits m) : w.vertexParity m = w.parity (leftCell z m) :=
  (parity_eq_vertexParity_of_corner w hm (leftCell_corner h).1 (leftCell_corner h).2).symm

/-! ## (G) -/

/-- **(G)** Adjacent tiles whose doubled cells and edge midpoint are off the walk are on the
same side. -/
theorem side_eq_of_adjacent (w : ClosedWalk) {p q : MW17.Pos}
    (h : UnitStep (Point.ofPosition p) (Point.ofPosition q)) (hp : ¬ w.Visits (dbl p))
    (hpq : ¬ w.Visits (midP p q)) (hq : ¬ w.Visits (dbl q)) :
    w.vertexParity (dbl p) = w.vertexParity (dbl q) :=
  (w.vertexParity_eq_of_unitStep (unitStep_dbl_midP h).1 hp hpq).trans
    (w.vertexParity_eq_of_unitStep (unitStep_dbl_midP h).2 hpq hq)

/-- **(G)** along a lattice path `f 0, …, f n` avoiding the walk. -/
theorem side_eq_along (w : ClosedWalk) (f : ℕ → MW17.Pos) (n : ℕ)
    (hstep : ∀ j < n, UnitStep (Point.ofPosition (f j)) (Point.ofPosition (f (j + 1))))
    (hcell : ∀ j ≤ n, ¬ w.Visits (dbl (f j)))
    (hmid : ∀ j < n, ¬ w.Visits (midP (f j) (f (j + 1)))) :
    w.vertexParity (dbl (f n)) = w.vertexParity (dbl (f 0)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [← ih (fun j hj => hstep j (by omega)) (fun j hj => hcell j (by omega))
      (fun j hj => hmid j (by omega))]
    exact (side_eq_of_adjacent w (hstep k (by omega)) (hcell k (by omega)) (hmid k (by omega))
      (hcell (k + 1) le_rfl)).symm

/-! ## (SR) -/

/-- A dual cell whose downward ray, on one of its two bounding columns, meets no vertex of the
walk has parity `0`. -/
theorem parity_eq_zero_of_ray (w : ClosedWalk) (c : Cell) (x : ℤ) (hx : x = c.1 ∨ x = c.1 + 1)
    (hray : ∀ j ≤ w.length, (w.vertex j).1 = x → c.2 < (w.vertex j).2) : w.parity c = 0 := by
  have h0 : w.crossingCount c = 0 := by
    unfold ClosedWalk.crossingCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj hc
    have hj' := Finset.mem_range.mp hj
    obtain ⟨hy, hle, hxs⟩ := hc
    have a1 := hray j hj'.le
    have a2 := hray (j + 1) hj'
    rcases hx with rfl | rfl <;> rcases hxs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (a1 h1) (by omega)
    · exact absurd (a2 h2) (by omega)
    · exact absurd (a2 h2) (by omega)
    · exact absurd (a1 h1) (by omega)
  unfold ClosedWalk.parity
  rw [h0, Nat.cast_zero]

/-- **(SR), eastward step.**  If the open south ray below the end `b` of an eastward step
`a → b` meets no vertex of the walk, the right (south) cell is exterior (parity 0) and, for a
simple walk, the left cell has parity 1. -/
theorem sr_east (w : ClosedWalk) (hs : w.IsSimple) {i : ℕ} (hi : i < w.length)
    (hE : w.vertex (i + 1) = ((w.vertex i).1 + 1, (w.vertex i).2))
    (hray : ∀ j ≤ w.length, (w.vertex j).1 = (w.vertex (i + 1)).1 →
      (w.vertex (i + 1)).2 ≤ (w.vertex j).2) :
    w.parity (rightCell (w.vertex i) (w.vertex (i + 1))) = 0 ∧
      w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) = 1 := by
  have hr : w.parity (rightCell (w.vertex i) (w.vertex (i + 1))) = 0 := by
    have hc : rightCell (w.vertex i) (w.vertex (i + 1)) = ((w.vertex i).1, (w.vertex i).2 - 1) := by
      rw [hE]; exact rightCell_east _ _
    rw [hc]
    refine parity_eq_zero_of_ray w _ ((w.vertex i).1 + 1) (Or.inr rfl) fun j hj hjx => ?_
    have := hray j hj (by rw [hjx, hE])
    rw [hE] at this
    simp only at this ⊢
    omega
  refine ⟨hr, ?_⟩
  have h2 := hs.rightCell_parity hi
  rw [hr] at h2
  generalize w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) = x at h2 ⊢
  revert x
  decide

/-- **(SR), westward step.**  Mirror image: the left (south) cell is exterior, the right cell
has parity 1. -/
theorem sr_west (w : ClosedWalk) (hs : w.IsSimple) {i : ℕ} (hi : i < w.length)
    (hW : w.vertex (i + 1) = ((w.vertex i).1 - 1, (w.vertex i).2))
    (hray : ∀ j ≤ w.length, (w.vertex j).1 = (w.vertex (i + 1)).1 →
      (w.vertex (i + 1)).2 ≤ (w.vertex j).2) :
    w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) = 0 ∧
      w.parity (rightCell (w.vertex i) (w.vertex (i + 1))) = 1 := by
  have hl : w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) = 0 := by
    have hc : leftCell (w.vertex i) (w.vertex (i + 1)) =
        ((w.vertex i).1 - 1, (w.vertex i).2 - 1) := by
      rw [hW]; exact leftCell_west _ _
    rw [hc]
    refine parity_eq_zero_of_ray w _ ((w.vertex i).1 - 1) (Or.inl rfl) fun j hj hjx => ?_
    have := hray j hj (by rw [hjx, hW])
    rw [hW] at this
    simp only at this ⊢
    omega
  refine ⟨hl, ?_⟩
  rw [hs.rightCell_parity hi, hl]
  decide

/-! ## (LP) -/

/-- **(LP)** A dual cell at or above the top of the walk has parity `0`. -/
theorem parity_eq_zero_of_above (w : ClosedWalk) {H : ℤ}
    (hlow : ∀ j ≤ w.length, (w.vertex j).2 ≤ H) (c : Cell) (hc : H ≤ c.2) : w.parity c = 0 := by
  obtain ⟨b, hb⟩ := w.exists_box
  refine w.parity_eq_zero_of_cellOutside (b := ⟨b.xmin, b.xmax, b.ymin, H⟩) ?_ ?_
  · intro j hj
    obtain ⟨h1, h2, h3, _⟩ := hb j hj
    exact ⟨h1, h2, h3, hlow j hj⟩
  · right; right; right
    exact hc

/-- **(LP)** in tile terms: if every vertex of the walk is at doubled height `≤ 2h - 2` (height
`≤ h - 1`), every tile at height `≥ h` is on the exterior side (parity 0). -/
theorem side_eq_zero_of_high (w : ClosedWalk) (h : ℤ)
    (hlow : ∀ j ≤ w.length, (w.vertex j).2 ≤ 2 * h - 2) (p : MW17.Pos) (hp : h ≤ p 1) :
    w.vertexParity (dbl p) = 0 :=
  parity_eq_zero_of_above w hlow _ (by simp only [dbl]; omega)

end MW17.Planar

end

/- Original source header (imports hoisted; attribution retained):
import Definitions.Def_MW17_defs
-/
/- Source lemmas.TNPrefix; source SHA256 79b64b623c028f9ed1003211fa0624dcb2747afdaa9587a8efc3e99549bba688 -/
section
set_option autoImplicit false


/-!
# D1: every producible state of the flipped-L system `T_N` is a prefix of `L`

Number the cells of the flipped L in growth order: `lpos N n` is `(n, 0)` for `n ≤ N + 1`
(seed, arm tiles, corner) and `(N + 1, n - (N + 1))` above the corner; `lval N n` is the tile
`T_N` places there (seed, `h_{n-1}`, corner, column tile).

`FlippedL.tinv_of_producible`: in every producible state of `T_N` (finite or omega), each
occupied cell is some `lpos N n`, carries `lval N n`, and every earlier cell `lpos N i`,
`i ≤ n`, is occupied.  Proof: induction over the one-tile history.  A new tile binds by one
positive glue to an occupied `lpos N n`; the glue analysis (`FlippedL.step_key`) shows that it
is either the backward neighbour (already occupied, contradicting vacancy) or the forward
neighbour `lpos N (n + 1)` carrying `lval N (n + 1)`.  The omega case passes to the union.

Corollaries: `value_eq_lval` (the tile at `(j, 0)` is `lval N j`), `lt_of_vacant` (if `(j, 0)`
is empty every tile lies strictly before `j`), `lpos_injective`, `lval_injective`.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u

/-! ## Named directions -/

@[simp] theorem mkTile_east {L : Type*} (n e s w : GluePort L) : mkTile n e s w east = e := rfl
@[simp] theorem mkTile_west {L : Type*} (n e s w : GluePort L) : mkTile n e s w west = w := rfl
@[simp] theorem mkTile_north {L : Type*} (n e s w : GluePort L) :
    mkTile n e s w north = n := rfl
@[simp] theorem mkTile_south {L : Type*} (n e s w : GluePort L) :
    mkTile n e s w south = s := rfl

@[simp] theorem east_opposite : east.opposite = west := rfl
@[simp] theorem west_opposite : west.opposite = east := rfl
@[simp] theorem north_opposite : north.opposite = south := rfl
@[simp] theorem south_opposite : south.opposite = north := rfl

@[simp] theorem east_step_zero : east.step 0 = 1 := by
  simp [east, Direction.step, AxisSign.coefficient]
@[simp] theorem east_step_one : east.step 1 = 0 := by
  simp [east, Direction.step]
@[simp] theorem west_step_zero : west.step 0 = -1 := by
  simp [west, Direction.step, AxisSign.coefficient]
@[simp] theorem west_step_one : west.step 1 = 0 := by
  simp [west, Direction.step]
@[simp] theorem north_step_zero : north.step 0 = 0 := by
  simp [north, Direction.step]
@[simp] theorem north_step_one : north.step 1 = 1 := by
  simp [north, Direction.step, AxisSign.coefficient]
@[simp] theorem south_step_zero : south.step 0 = 0 := by
  simp [south, Direction.step]
@[simp] theorem south_step_one : south.step 1 = -1 := by
  simp [south, Direction.step, AxisSign.coefficient]

/-- The four directions of the plane. -/
theorem dir_cases (e : Direction 2) : e = east ∨ e = west ∨ e = north ∨ e = south := by
  rcases e with ⟨a, s⟩
  fin_cases a <;> cases s
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl rfl))

/-- Two points of the plane with equal coordinates are equal. -/
theorem pos_ext {p q : Pos} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

namespace FlippedL



/-! ## The cells of the flipped L in growth order -/















/-! ## Glues -/





/-! ## The one-step glue analysis -/



/-! ## The prefix invariant -/

















end FlippedL

end MW17









end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.PlanarToolkit
import lemmas.TNPrefix
-/
/- Source Lemmas.CurveKit; source SHA256 64f89265505b809854f00f840dae98bb2ed943b24ce2a0167093bf47d2f82628 -/
section
set_option autoImplicit false


/-!
# F16 curve kit: the closed curves of Part A as closed walks on the doubled lattice

ANSWER-d7 §§3, 4, 6.  Every curve of Claim U, Lemma T and Lemma S is a concatenation of
* arcs of tile paths: the cells `dbl c_i` and edge midpoints `midP c_i c_{i+1}` of a cell
  sequence `c`, i.e. `dpt c j = c (j/2) + c ((j+1)/2)` for a range of `j`;
* vertical runs at odd doubled abscissa (rays below glue midpoints, segments of `l`);
* horizontal runs (the bottom segment of Claim U).
A `Seg` is a finite point sequence; `Seg.cat` concatenates; `Seg.close` closes it into a
`ClosedWalk` (port GEO1), whose `Visits` is `Seg.Mem` and whose simplicity is `Seg.Inj`.
-/

namespace MW17.Curve

open Tile Tile.ATAM Tile.Geometry Tile.Geometry.Planar Tile.Geometry.Planar.ClosedWalk
open MW17 MW17.Planar

/-! ## Lattice neighbours -/

/-- Two tile positions are lattice neighbours. -/
def Nbr (p q : MW17.Pos) : Prop := UnitStep (Point.ofPosition p) (Point.ofPosition q)

theorem nbr_iff (p q : MW17.Pos) : Nbr p q ↔
    (q 0 = p 0 + 1 ∧ q 1 = p 1) ∨ (q 0 = p 0 - 1 ∧ q 1 = p 1) ∨
      (q 0 = p 0 ∧ q 1 = p 1 + 1) ∨ (q 0 = p 0 ∧ q 1 = p 1 - 1) := by
  simp [Nbr, UnitStep, Point.ofPosition]

theorem Nbr.symm {p q : MW17.Pos} (h : Nbr p q) : Nbr q p := by
  rw [nbr_iff] at h ⊢; omega



theorem nbr_of_interacts {Label : Type*} [DecidableEq Label] {S : System 2 Label}
    {a b : PTile Label} (h : Interacts S a b) : Nbr a.1 b.1 := by
  obtain ⟨e, he, -⟩ := h
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  simp only [Position.translate_apply] at h0 h1
  rw [nbr_iff]
  rcases dir_cases e with rfl | rfl | rfl | rfl <;>
    simp only [east_step_zero, east_step_one, west_step_zero, west_step_one, north_step_zero,
      north_step_one, south_step_zero, south_step_one] at h0 h1 <;> omega

theorem nbr_of_isPath {Label : Type*} [DecidableEq Label] {S : System 2 Label}
    {P : List (PTile Label)} (hP : IsPath S P) {i : ℕ} (hi : i + 1 < P.length) :
    Nbr (ps P i) (ps P (i + 1)) :=
  nbr_of_interacts (hP.1 i hi)

theorem midP_eq_iff_mid2 {Label : Type*} (P : List (PTile Label)) (i : ℕ) :
    midP (ps P i) (ps P (i + 1)) = (mid2 P i 0, mid2 P i 1) := by
  simp [midP, mid2]

/-- The midpoint of a lattice edge determines the edge. -/
theorem midP_inj {p q p' q' : MW17.Pos} (h : Nbr p q) (h' : Nbr p' q')
    (e : midP p q = midP p' q') : (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  simp only [midP, Prod.mk.injEq] at e
  rw [nbr_iff] at h h'
  rcases h with h | h | h | h <;> rcases h' with h' | h' | h' | h' <;>
    first
    | (left; exact ⟨pos_ext (by omega) (by omega), pos_ext (by omega) (by omega)⟩)
    | (right; exact ⟨pos_ext (by omega) (by omega), pos_ext (by omega) (by omega)⟩)

theorem dbl_ne_midP {p q r : MW17.Pos} (h : Nbr q r) : dbl p ≠ midP q r := by
  intro e
  simp only [dbl, midP, Prod.mk.injEq] at e
  rw [nbr_iff] at h
  omega

theorem dbl_inj {p q : MW17.Pos} (e : dbl p = dbl q) : p = q := by
  simp only [dbl, Prod.mk.injEq] at e
  exact pos_ext (by omega) (by omega)



/-! ## Segments -/

/-- A finite point sequence `f 0, …, f (n - 1)`. -/
structure Seg where
  n : ℕ
  f : ℕ → Point

namespace Seg

def Mem (A : Seg) (p : Point) : Prop := ∃ i < A.n, A.f i = p

def Steps (A : Seg) : Prop := ∀ i, i + 1 < A.n → UnitStep (A.f i) (A.f (i + 1))

def Inj (A : Seg) : Prop := ∀ i < A.n, ∀ j < A.n, A.f i = A.f j → i = j

def cat (A B : Seg) : Seg := ⟨A.n + B.n, fun i => if i < A.n then A.f i else B.f (i - A.n)⟩

theorem cat_n (A B : Seg) : (A.cat B).n = A.n + B.n := rfl

theorem cat_f (A B : Seg) (i : ℕ) :
    (A.cat B).f i = if i < A.n then A.f i else B.f (i - A.n) := rfl

theorem cat_f_left (A B : Seg) {i : ℕ} (hi : i < A.n) : (A.cat B).f i = A.f i := by
  simp [cat_f, hi]

theorem cat_f_right (A B : Seg) (j : ℕ) : (A.cat B).f (A.n + j) = B.f j := by
  simp [cat_f]

theorem cat_f_ge (A B : Seg) {i : ℕ} (hi : A.n ≤ i) : (A.cat B).f i = B.f (i - A.n) := by
  simp [cat_f, show ¬ i < A.n by omega]

theorem cat_f_last (A B : Seg) (hB : 0 < B.n) : (A.cat B).f ((A.cat B).n - 1) = B.f (B.n - 1) := by
  rw [cat_n, cat_f_ge A B (by omega)]
  congr 1
  omega

theorem cat_f_zero (A B : Seg) (hA : 0 < A.n) : (A.cat B).f 0 = A.f 0 := cat_f_left A B hA

theorem cat_mem {A B : Seg} {p : Point} : (A.cat B).Mem p ↔ A.Mem p ∨ B.Mem p := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i < A.n
    · exact Or.inl ⟨i, h, (cat_f_left A B h).symm⟩
    · refine Or.inr ⟨i - A.n, by rw [cat_n] at hi; omega, ?_⟩
      rw [cat_f_ge A B (by omega)]
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨i, by rw [cat_n]; omega, cat_f_left A B hi⟩
    · exact ⟨A.n + j, by rw [cat_n]; omega, cat_f_right A B j⟩

theorem cat_steps {A B : Seg} (hA : A.Steps) (hB : B.Steps)
    (hj : 0 < A.n → 0 < B.n → UnitStep (A.f (A.n - 1)) (B.f 0)) : (A.cat B).Steps := by
  intro i hi
  rw [cat_n] at hi
  by_cases h1 : i + 1 < A.n
  · rw [cat_f_left A B h1, cat_f_left A B (by omega)]
    exact hA i h1
  · by_cases h2 : i < A.n
    · have hi' : i = A.n - 1 := by omega
      rw [cat_f_left A B h2, cat_f_ge A B (by omega), show i + 1 - A.n = 0 by omega, hi']
      exact hj (by omega) (by omega)
    · rw [cat_f_ge A B (by omega), cat_f_ge A B (by omega),
        show i + 1 - A.n = i - A.n + 1 by omega]
      exact hB _ (by omega)

theorem cat_inj {A B : Seg} (hA : A.Inj) (hB : B.Inj)
    (hd : ∀ p, A.Mem p → B.Mem p → False) : (A.cat B).Inj := by
  intro i hi j hj h
  rw [cat_n] at hi hj
  rw [cat_f, cat_f] at h
  split_ifs at h with h1 h2 h2
  · exact hA i h1 j h2 h
  · exact (hd _ ⟨i, h1, rfl⟩ ⟨j - A.n, by omega, h.symm⟩).elim
  · exact (hd _ ⟨j, h2, rfl⟩ ⟨i - A.n, by omega, h⟩).elim
  · have := hB _ (by omega) _ (by omega) h
    omega

/-- Close a sequence into a closed walk (the last point steps back to the first). -/
def close (A : Seg) (hs : A.Steps) (hc : 0 < A.n → UnitStep (A.f (A.n - 1)) (A.f 0)) :
    ClosedWalk where
  length := A.n
  vertex := fun i => A.f (i % A.n)
  step := by
    intro i hi
    show UnitStep (A.f (i % A.n)) (A.f ((i + 1) % A.n))
    rw [Nat.mod_eq_of_lt hi]
    by_cases h : i + 1 < A.n
    · rw [Nat.mod_eq_of_lt h]
      exact hs i h
    · rw [show i + 1 = A.n by omega, Nat.mod_self, show i = A.n - 1 by omega]
      exact hc (by omega)
  closed := by simp [Nat.mod_self]

variable {A : Seg} {hs : A.Steps} {hc : 0 < A.n → UnitStep (A.f (A.n - 1)) (A.f 0)}



theorem close_vertex {i : ℕ} (hi : i < A.n) : (A.close hs hc).vertex i = A.f i := by
  show A.f (i % A.n) = A.f i
  rw [Nat.mod_eq_of_lt hi]

theorem close_visits (hpos : 0 < A.n) {p : Point} : (A.close hs hc).Visits p ↔ A.Mem p := by
  constructor
  · rintro ⟨i, -, h⟩
    exact ⟨i % A.n, Nat.mod_lt _ hpos, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, le_of_lt hi, by rw [close_vertex hi]; exact h⟩

theorem close_isSimple (h3 : 3 ≤ A.n) (hi : A.Inj) : (A.close hs hc).IsSimple :=
  ⟨h3, fun i hi' j hj h => by
    rw [close_vertex hi', close_vertex hj] at h
    exact hi i hi' j hj h⟩

theorem close_vertex_mem (hpos : 0 < A.n) (j : ℕ) : A.Mem ((A.close hs hc).vertex j) :=
  ⟨j % A.n, Nat.mod_lt _ hpos, rfl⟩

section cat4




















end cat4

end Seg

/-! ## Pieces -/

/-- Vertical run `(x, y0 + σ i)`, `i < n`. -/
def vert (x y0 σ : ℤ) (n : ℕ) : Seg := ⟨n, fun i => (x, y0 + σ * i)⟩

/-- Horizontal run `(x0 + σ i, y)`, `i < n`. -/
def horiz (x0 y σ : ℤ) (n : ℕ) : Seg := ⟨n, fun i => (x0 + σ * i, y)⟩

@[simp] theorem vert_n (x y0 σ : ℤ) (n : ℕ) : (vert x y0 σ n).n = n := rfl
@[simp] theorem horiz_n (x0 y σ : ℤ) (n : ℕ) : (horiz x0 y σ n).n = n := rfl

theorem vert_f (x y0 σ : ℤ) (n i : ℕ) : (vert x y0 σ n).f i = (x, y0 + σ * i) := rfl


theorem vert_mem {x y0 σ : ℤ} {n : ℕ} {p : Point} :
    (vert x y0 σ n).Mem p ↔ ∃ i < n, p = (x, y0 + σ * i) := by
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩



theorem unitStep_vert (x y σ : ℤ) (hσ : σ = 1 ∨ σ = -1) : UnitStep (x, y) (x, y + σ) := by
  unfold UnitStep
  rcases hσ with rfl | rfl
  · right; right; left; exact ⟨rfl, rfl⟩
  · right; right; right; exact ⟨rfl, by ring⟩



theorem vert_steps (x y0 σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ) : (vert x y0 σ n).Steps := by
  intro i _
  rw [vert_f, vert_f, show y0 + σ * ((i + 1 : ℕ) : ℤ) = (y0 + σ * i) + σ by push_cast; ring]
  exact unitStep_vert _ _ _ hσ



theorem vert_inj (x y0 σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ) : (vert x y0 σ n).Inj := by
  intro i _ j _ h
  simp only [vert, Prod.mk.injEq] at h
  rcases hσ with rfl | rfl <;> omega



/-! ## Arcs of cell sequences -/

/-- The `j`-th doubled point of the cell sequence `c`: `dbl (c i)` for `j = 2i`,
`midP (c i) (c (i+1))` for `j = 2i + 1`. -/
def dpt (c : ℕ → MW17.Pos) (j : ℕ) : Point :=
  (c (j / 2) 0 + c ((j + 1) / 2) 0, c (j / 2) 1 + c ((j + 1) / 2) 1)

theorem dpt_even (c : ℕ → MW17.Pos) (i : ℕ) : dpt c (2 * i) = dbl (c i) := by
  simp only [dpt, dbl, show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega]
  ext <;> simp only <;> ring

theorem dpt_odd (c : ℕ → MW17.Pos) (i : ℕ) : dpt c (2 * i + 1) = midP (c i) (c (i + 1)) := by
  simp only [dpt, midP, show (2 * i + 1) / 2 = i by omega, show (2 * i + 1 + 1) / 2 = i + 1 by omega]

/-- Arc: the points `dpt c (a + i)`, `i < n`. -/
def arc (c : ℕ → MW17.Pos) (a n : ℕ) : Seg := ⟨n, fun i => dpt c (a + i)⟩

theorem arc_f (c : ℕ → MW17.Pos) (a n i : ℕ) : (arc c a n).f i = dpt c (a + i) := rfl

theorem arc_n (c : ℕ → MW17.Pos) (a n : ℕ) : (arc c a n).n = n := rfl

theorem arc_mem {c : ℕ → MW17.Pos} {a n : ℕ} {p : Point} :
    (arc c a n).Mem p ↔ ∃ j, a ≤ j ∧ j < a + n ∧ dpt c j = p := by
  constructor
  · rintro ⟨i, hi, rfl⟩; rw [arc_n] at hi; exact ⟨a + i, by omega, by omega, rfl⟩
  · rintro ⟨j, h1, h2, rfl⟩
    exact ⟨j - a, by rw [arc_n]; omega, by simp only [arc_f]; congr 1; omega⟩

theorem dpt_of_even {c : ℕ → MW17.Pos} {t i : ℕ} (h : t = 2 * i) : dpt c t = dbl (c i) := by
  subst h; exact dpt_even c i

theorem dpt_of_odd {c : ℕ → MW17.Pos} {t i : ℕ} (h : t = 2 * i + 1) :
    dpt c t = midP (c i) (c (i + 1)) := by
  subst h; exact dpt_odd c i

/-- A point of an arc is a doubled cell or a glue midpoint, in coordinates. -/
theorem arc_pt {c : ℕ → MW17.Pos} {a n : ℕ} {q : Point} (h : (arc c a n).Mem q) :
    (∃ i, a ≤ 2 * i ∧ 2 * i < a + n ∧ q = (2 * c i 0, 2 * c i 1)) ∨
      (∃ i, a ≤ 2 * i + 1 ∧ 2 * i + 1 < a + n ∧
        q = (c i 0 + c (i + 1) 0, c i 1 + c (i + 1) 1)) := by
  obtain ⟨t, h1, h2, rfl⟩ := arc_mem.1 h
  rcases Nat.even_or_odd' t with ⟨i, rfl | rfl⟩
  · exact Or.inl ⟨i, h1, h2, dpt_even c i⟩
  · exact Or.inr ⟨i, h1, h2, dpt_odd c i⟩



theorem dpt_step (c : ℕ → MW17.Pos) (j : ℕ) (h : Nbr (c (j / 2)) (c (j / 2 + 1))) :
    UnitStep (dpt c j) (dpt c (j + 1)) := by
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [show 2 * i / 2 = i by omega] at h
    rw [dpt_even, show 2 * i + 1 = 2 * i + 1 from rfl, dpt_odd]
    exact (unitStep_dbl_midP h).1
  · rw [show (2 * i + 1) / 2 = i by omega] at h
    rw [dpt_odd, show 2 * i + 1 + 1 = 2 * (i + 1) by omega, dpt_even]
    exact (unitStep_dbl_midP h).2

theorem arc_steps (c : ℕ → MW17.Pos) (a n : ℕ)
    (hadj : ∀ j, a ≤ j → j + 1 < a + n → Nbr (c (j / 2)) (c (j / 2 + 1))) :
    (arc c a n).Steps := by
  intro i hi
  rw [arc_n] at hi
  simp only [arc_f, show a + (i + 1) = a + i + 1 by omega]
  exact dpt_step c (a + i) (hadj _ (by omega) (by omega))

/-- Two equal doubled points: both cells (equal), or both midpoints of the same edge. -/
theorem dpt_eq (c : ℕ → MW17.Pos) {j j' : ℕ} (hj : Nbr (c (j / 2)) (c (j / 2 + 1)))
    (hj' : Nbr (c (j' / 2)) (c (j' / 2 + 1))) (h : dpt c j = dpt c j') :
    (∃ i i', j = 2 * i ∧ j' = 2 * i' ∧ c i = c i') ∨
      (∃ i i', j = 2 * i + 1 ∧ j' = 2 * i' + 1 ∧
        ((c i = c i' ∧ c (i + 1) = c (i' + 1)) ∨ (c i = c (i' + 1) ∧ c (i + 1) = c i'))) := by
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' j' with ⟨i', rfl | rfl⟩
  · rw [dpt_even, dpt_even] at h
    exact Or.inl ⟨i, i', rfl, rfl, dbl_inj h⟩
  · rw [show (2 * i' + 1) / 2 = i' by omega] at hj'
    rw [dpt_even, dpt_odd] at h
    exact absurd h (dbl_ne_midP hj')
  · rw [show (2 * i + 1) / 2 = i by omega] at hj
    rw [dpt_odd, dpt_even] at h
    exact absurd h.symm (dbl_ne_midP hj)
  · rw [show (2 * i + 1) / 2 = i by omega] at hj
    rw [show (2 * i' + 1) / 2 = i' by omega] at hj'
    rw [dpt_odd, dpt_odd] at h
    exact Or.inr ⟨i, i', rfl, rfl, midP_inj hj hj' h⟩

/-- An arc of a cell sequence without repeated cells has no repeated point. -/
theorem arc_inj (c : ℕ → MW17.Pos) (a n : ℕ)
    (hadj : ∀ j, a ≤ j → j < a + n → Nbr (c (j / 2)) (c (j / 2 + 1)))
    (hinj : ∀ i i', a ≤ 2 * i + 1 → 2 * i ≤ a + n → a ≤ 2 * i' + 1 → 2 * i' ≤ a + n →
      c i = c i' → i = i') :
    (arc c a n).Inj := by
  intro u hu v hv h
  rw [arc_n] at hu hv
  simp only [arc_f] at h
  rcases dpt_eq c (hadj _ (by omega) (by omega)) (hadj _ (by omega) (by omega)) h with
    ⟨i, i', e1, e2, hc⟩ | ⟨i, i', e1, e2, hc | hc⟩
  · have := hinj i i' (by omega) (by omega) (by omega) (by omega) hc
    omega
  · have := hinj i i' (by omega) (by omega) (by omega) (by omega) hc.1
    omega
  · have h1 := hinj i (i' + 1) (by omega) (by omega) (by omega) (by omega) hc.1
    have h2 := hinj (i + 1) i' (by omega) (by omega) (by omega) (by omega) hc.2
    omega

/-! ## Side constancy along runs and parity facts -/



/-- On a simple closed walk all right cells have the same parity. -/
theorem rightParity_eq (w : ClosedWalk) (hs : w.IsSimple) {i j : ℕ} (hi : i < w.length)
    (hj : j < w.length) :
    w.parity (rightCell (w.vertex i) (w.vertex (i + 1))) =
      w.parity (rightCell (w.vertex j) (w.vertex (j + 1))) := by
  rw [hs.rightCell_parity hi, hs.rightCell_parity hj, hs.leftCell_parity_const i hi,
    hs.leftCell_parity_const j hj]



end MW17.Curve

end

/- Original source header (imports hoisted; attribution retained):
import Definitions.Def_Tile_ATAM_Replay_r3
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
-/
/- Source Tile.ATAM.Paths.Typed; source SHA256 5f15f842d703501ca86ef746b651ddfc1b66028db912524eb57e097a0ee1d9a1 -/
section
set_option autoImplicit false


/-!
# Typed words, typed paths and typed rays

Plan §7.3 ("Typed finite path", "One-way infinite typed ray") and §7.10 row
`ATAM/Paths/Typed`.  A *node* is a lattice position together with an actual tile type.

* A `TypedWord` is a finite node list.  It may be empty: empty `take`/`drop` results are
  words, never paths.
* A `TypedPath` is a **nonempty** word whose positions are pairwise distinct and whose
  consecutive nodes are joined by the core oriented positive bond `PositiveRouteStep`
  (`Tile/ATAM/Replay.lean`), read from the earlier node (parent) to the later node (child).
* A `TypedRay` is an `ℕ`-indexed node sequence with injective positions and positive
  consecutive steps.  A ray is not a producible object by itself; a separate omega
  production (`Tile.ATAM.Paths.anchored_omegaRun`) is needed for that.

Inventory membership, avoidance of a configuration and anchoring are *not* part of these
objects; they are separate predicates (`Tile/ATAM/Paths/Anchored.lean`).

The positive step relation is the core one, so `PositiveLabeledPath` (the core replay
input) is exactly the chain condition on `parent :: tail`
(`Tile.ATAM.Paths.positiveLabeledPath_iff_isChain`).

## Exported declarations (plan §7.10 row `ATAM/Paths/Typed`)

* `Tile.ATAM.Paths.Node`, `Tile.ATAM.Paths.Node.translate` — typed node [PATH1].
* `Tile.ATAM.Paths.TypedWord`, `Tile.ATAM.Paths.TypedWord.positions`,
  `Tile.ATAM.Paths.TypedWord.translate`, `Tile.ATAM.Paths.TypedWord.SimplePositive`
  — possibly empty words and their (possibly empty) simple positive-bond condition [PATH1].
* `Tile.ATAM.Paths.TypedPath` (+ `.head`, `.last`, `.single`, `.translate`, `.take`,
  `.segment`, `.append` and their `_nodes`/`_head`/`_last` lemmas) — nonempty simple
  positive typed path and its operations [PATH1].
* `Tile.ATAM.Paths.TypedRay`, `Tile.ATAM.Paths.TypedRay.positionsInjective`,
  `Tile.ATAM.Paths.TypedRay.prefixPath`, `Tile.ATAM.Paths.TypedRay.prefixPath_nodes`
  — one-way infinite typed ray and its finite prefix restriction [PATH1].
* `Tile.ATAM.Paths.typedPath_operations` — translation, `take`/`drop`, exact append
  criterion and contiguous segments [PATH1].
* `Tile.ATAM.Paths.positiveLabeledPath_iff_isChain` — adapter to the core
  `PositiveLabeledPath` [PATH1].
* `Tile.ATAM.Paths.PositiveRouteStep.coord_le`, `Tile.ATAM.Paths.PositiveRouteStep.le_coord`
  — a positive step changes each coordinate by at most one [PATH6 input].
* `Tile.ATAM.Paths.TypedWord.exists_firstIndex` — generic first index satisfying a
  decidable position predicate [PATH6].
* `Tile.ATAM.Paths.firstHeight_prefix` — unique first index at height `h` along any axis,
  with all earlier nodes strictly below `h` [PATH6].
* `Tile.ATAM.Paths.TypedPath.take_subset`, `Tile.ATAM.Paths.TypedPath.take_head`,
  `Tile.ATAM.Paths.TypedPath.take_last` — the first-height prefix keeps the head and the
  node set, so inventory, typing and anchoring pass to it [PATH6].
-/

namespace Tile
namespace ATAM
namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*}



/-- Translate the position of a node, keeping its tile type. -/
def Node.translate (v : Position d) (n : Node d PortState) : Node d PortState :=
  (Position.translate v n.1, n.2)

@[simp]
theorem Node.translate_fst (v : Position d) (n : Node d PortState) :
    (n.translate v).1 = Position.translate v n.1 := rfl

@[simp]
theorem Node.translate_snd (v : Position d) (n : Node d PortState) :
    (n.translate v).2 = n.2 := rfl



namespace TypedWord

/-- The list of positions of a word. -/
def positions (w : TypedWord d PortState) : List (Position d) := w.map Prod.fst

/-- Translate every position of a word by one common vector. -/
def translate (v : Position d) (w : TypedWord d PortState) : TypedWord d PortState :=
  w.map (Node.translate v)

/-- A (possibly empty) word with pairwise distinct positions and an oriented positive
core bond from every node to its successor. -/
def SimplePositive (law : Model.InteractionLaw PortState) (w : TypedWord d PortState) :
    Prop :=
  (positions w).Nodup ∧ w.IsChain (PositiveRouteStep law)

end TypedWord

/-- A typed path: a nonempty word with distinct positions and positive consecutive core
route steps (plan §7.3; P r07 C2.0).  Inventory, avoidance and anchoring are separate. -/
structure TypedPath (d : ℕ) (law : Model.InteractionLaw PortState) where
  /-- The nodes, in path order. -/
  nodes : TypedWord d PortState
  /-- A path has at least one node. -/
  ne_nil : nodes ≠ []
  /-- Distinct positions and positive consecutive steps. -/
  simple : TypedWord.SimplePositive law nodes

namespace TypedPath

variable {law : Model.InteractionLaw PortState}

/-- First node. -/
def head (P : TypedPath d law) : Node d PortState := P.nodes.head P.ne_nil

/-- Last node. -/
def last (P : TypedPath d law) : Node d PortState := P.nodes.getLast P.ne_nil





/-- The one-node path. -/
def single (n : Node d PortState) : TypedPath d law where
  nodes := [n]
  ne_nil := List.cons_ne_nil n []
  simple := ⟨by simp [TypedWord.positions], List.isChain_singleton n⟩

@[simp] theorem single_nodes (n : Node d PortState) :
    (single (law := law) n).nodes = [n] := rfl

@[simp] theorem single_head (n : Node d PortState) : (single (law := law) n).head = n := rfl

@[simp] theorem single_last (n : Node d PortState) : (single (law := law) n).last = n := rfl

end TypedPath

/-- A one-way infinite typed ray: injective positions and positive consecutive steps. -/
structure TypedRay (d : ℕ) (law : Model.InteractionLaw PortState) where
  /-- The `n`-th node. -/
  node : ℕ → Node d PortState
  /-- Positions are pairwise distinct. -/
  injective : Function.Injective fun n => (node n).1
  /-- Every node has an oriented positive bond to its successor. -/
  step : ∀ n, PositiveRouteStep law (node n) (node (n + 1))

/-! ## Basic word facts -/

namespace TypedWord

variable {law : Model.InteractionLaw PortState}

@[simp] theorem positions_nil : positions ([] : TypedWord d PortState) = [] := rfl

@[simp] theorem positions_cons (n : Node d PortState) (w : TypedWord d PortState) :
    positions (n :: w) = n.1 :: positions w := rfl

@[simp] theorem positions_append (w₁ w₂ : TypedWord d PortState) :
    positions (w₁ ++ w₂) = positions w₁ ++ positions w₂ := by
  simp [positions]

theorem mem_positions {w : TypedWord d PortState} {p : Position d} :
    p ∈ positions w ↔ ∃ n ∈ w, n.1 = p := by
  simp [positions]

/-- Translation preserves simplicity and positive steps. -/
theorem SimplePositive.translate {w : TypedWord d PortState}
    (h : SimplePositive law w) (v : Position d) :
    SimplePositive law (w.translate v) := by
  refine ⟨?_, ?_⟩
  · have hmap : positions (w.translate v) = (positions w).map (Position.translate v) := by
      simp [positions, TypedWord.translate, Function.comp_def]
    rw [hmap]
    exact h.1.map (Position.translate_injective v)
  · unfold TypedWord.translate
    rw [List.isChain_map]
    exact h.2.imp fun a b hab => hab.translate v

theorem SimplePositive.take {w : TypedWord d PortState}
    (h : SimplePositive law w) (n : ℕ) : SimplePositive law (w.take n) := by
  refine ⟨?_, h.2.take n⟩
  have : positions (w.take n) = (positions w).take n := by simp [positions, List.map_take]
  rw [this]
  exact h.1.sublist (List.take_sublist n _)

theorem SimplePositive.drop {w : TypedWord d PortState}
    (h : SimplePositive law w) (n : ℕ) : SimplePositive law (w.drop n) := by
  refine ⟨?_, h.2.drop n⟩
  have : positions (w.drop n) = (positions w).drop n := by simp [positions, List.map_drop]
  rw [this]
  exact h.1.sublist (List.drop_sublist n _)

/-- Exact append criterion: two simple positive words concatenate to a simple positive
word iff their position sets are disjoint and the seam carries a positive step. -/
theorem simplePositive_append (w₁ w₂ : TypedWord d PortState) :
    SimplePositive law (w₁ ++ w₂) ↔
      SimplePositive law w₁ ∧ SimplePositive law w₂ ∧
        (∀ x ∈ positions w₁, ∀ y ∈ positions w₂, x ≠ y) ∧
          ∀ x ∈ w₁.getLast?, ∀ y ∈ w₂.head?, PositiveRouteStep law x y := by
  unfold SimplePositive
  rw [positions_append, List.nodup_append, List.isChain_append]
  constructor
  · rintro ⟨⟨h1, h2, hd⟩, c1, c2, hs⟩
    exact ⟨⟨h1, c1⟩, ⟨h2, c2⟩, hd, hs⟩
  · rintro ⟨⟨h1, c1⟩, ⟨h2, c2⟩, hd, hs⟩
    exact ⟨⟨h1, h2, hd⟩, c1, c2, hs⟩

end TypedWord

/-! ## Operations on typed paths -/

namespace TypedPath

variable {law : Model.InteractionLaw PortState}









/-- Translation of a typed path. -/
def translate (v : Position d) (P : TypedPath d law) : TypedPath d law where
  nodes := P.nodes.translate v
  ne_nil := by simpa [TypedWord.translate] using P.ne_nil
  simple := P.simple.translate v

@[simp] theorem translate_nodes (v : Position d) (P : TypedPath d law) :
    (P.translate v).nodes = P.nodes.map (Node.translate v) := rfl

/-- The prefix of the first `n` nodes, `0 < n`. -/
def take (P : TypedPath d law) (n : ℕ) (hn : 0 < n) : TypedPath d law where
  nodes := P.nodes.take n
  ne_nil := by
    intro h
    rw [List.take_eq_nil_iff] at h
    rcases h with h | h
    · omega
    · exact P.ne_nil h
  simple := P.simple.take n

@[simp] theorem take_nodes (P : TypedPath d law) (n : ℕ) (hn : 0 < n) :
    (P.take n hn).nodes = P.nodes.take n := rfl







/-- The inclusive contiguous segment `P[a..b]`. -/
def segment (P : TypedPath d law) (a b : ℕ) (hab : a ≤ b) (hb : b < P.nodes.length) :
    TypedPath d law where
  nodes := (P.nodes.drop a).take (b + 1 - a)
  ne_nil := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_take, List.length_drop, List.length_nil] at hlen
    omega
  simple := (P.simple.drop a).take _

@[simp] theorem segment_nodes (P : TypedPath d law) (a b : ℕ) (hab : a ≤ b)
    (hb : b < P.nodes.length) :
    (P.segment a b hab hb).nodes = (P.nodes.drop a).take (b + 1 - a) := rfl





/-- Append two paths with disjoint positions whose seam carries a positive step. -/
def append (P Q : TypedPath d law)
    (hdisj : ∀ x ∈ P.nodes.positions, ∀ y ∈ Q.nodes.positions, x ≠ y)
    (hseam : PositiveRouteStep law P.last Q.head) : TypedPath d law where
  nodes := P.nodes ++ Q.nodes
  ne_nil := by simp [P.ne_nil]
  simple := by
    rw [TypedWord.simplePositive_append]
    refine ⟨P.simple, Q.simple, hdisj, ?_⟩
    intro x hx y hy
    rw [List.getLast?_eq_getLast P.ne_nil, Option.mem_some_iff] at hx
    rw [List.head?_eq_head Q.ne_nil, Option.mem_some_iff] at hy
    subst x y
    exact hseam

@[simp] theorem append_nodes (P Q : TypedPath d law) hdisj hseam :
    (P.append Q hdisj hseam).nodes = P.nodes ++ Q.nodes := rfl





end TypedPath

namespace TypedRay

variable {law : Model.InteractionLaw PortState}



/-- Restriction of a ray to its first `n + 1` nodes. -/
def prefixPath (r : TypedRay d law) (n : ℕ) : TypedPath d law where
  nodes := (List.range (n + 1)).map r.node
  ne_nil := by simp
  simple := by
    refine ⟨?_, ?_⟩
    · have : TypedWord.positions ((List.range (n + 1)).map r.node) =
          (List.range (n + 1)).map (fun k => (r.node k).1) := by
        simp [TypedWord.positions, Function.comp_def]
      rw [this]
      exact (List.nodup_range).map r.injective
    · rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.getElem_map, List.getElem_range]
      exact r.step i

@[simp] theorem prefixPath_nodes (r : TypedRay d law) (n : ℕ) :
    (r.prefixPath n).nodes = (List.range (n + 1)).map r.node := rfl

end TypedRay

/-! ## PATH1: the operations theorem -/





/-! ## PATH6: first index and first height -/









/-! ## Non-vacuity: a planar vertical path crossing height one -/

namespace Example













end Example

end Paths
end ATAM
end Tile

end

/- Original source header (imports hoisted; attribution retained):
import Tile.ATAM.Paths.Anchored
import Definitions.Def_Tile_ATAM_Transitivity_r3
-/
/- Source Tile.ATAM.Paths.Compatible; source SHA256 a393ffc0df3324d013c88454441c9b40a725f94e6a7ad2fd9006303204119092 -/
section
set_option autoImplicit false


/-!
# Compatible-prefix replay and persistent conflicts

Plan §7.3 ("Compatible-prefix replay", "Conflict / compatibility") and §7.10 row
`ATAM/Paths/Compatible`.

A typed word projects to a partial assembly `TypedWord.asm` (first occurrence wins; on a
position-simple word every node is read back exactly).  Compatibility of a word with a
configuration is the **core** relation `Configuration.Compatible α (asm w)`; the pointwise
form `TypedWord.CompatibleWith` and the conflict predicate `TypedWord.Conflict` (a common
position carrying a *different* tile type, not mere geometric intersection) are adapters.

* **PATH3** (`compatiblePrefix_replay`).  Scan a nonempty simple positive inventory word
  `E` against a legal state `α` from an occupied parent bonded to `E₀`: agreeing occupied
  nodes are accepted (skipped), vacant nodes are placed, and the scan stops before the first
  occupied disagreement.  The three outputs are kept apart: the recorded prefix
  `F = compatiblePrefix α E`, the fresh-placement sublist `J = freshPlacements α E` (which
  omits the agreement nodes) and the legal union `β = α ∪ asm F`, reached from `α` by an
  exact `PlacementRun` whose placement list is `J`.  If `F ≠ E`, the next node of `E` is
  occupied in `α` by a different tile type.  Produced `α` gives produced `β`.
* **PATH5** (`conflict_mono`).  A conflict of a simple typed path with `α` persists in every
  extension `β ⊇ α`; then `asm P ⊄ β` and `β` is not compatible with `asm P`.  In particular
  it persists along finite or omega production (`conflict_mono_of_produces`).

## Exported declarations (plan §7.10 row `ATAM/Paths/Compatible`)

* `Tile.ATAM.Paths.TypedWord.asm` (+ `asm_nil`, `asm_cons`, `asm_eq_none_iff`,
  `asm_of_mem`, `mem_of_asm_eq_some`) — the partial assembly of a word [PATH3, PATH5].
* `Tile.ATAM.Paths.TypedWord.AgreesWith`, `Tile.ATAM.Paths.TypedWord.CompatibleWith`,
  `Tile.ATAM.Paths.TypedWord.Conflict` — pointwise agreement and conflict [PATH5].
* `Tile.ATAM.Paths.TypedWord.compatible_iff_compatibleWith`,
  `Tile.ATAM.Paths.TypedWord.conflict_iff_not_compatible` — adapters to the core
  `Configuration.Compatible` [PATH5].
* `Tile.ATAM.Paths.compatiblePrefix`, `Tile.ATAM.Paths.freshPlacements` — the recorded
  prefix `F` and the fresh placements `J` [PATH3].
* `Tile.ATAM.Paths.compatiblePrefix_prefix`, `Tile.ATAM.Paths.compatiblePrefix_agrees`,
  `Tile.ATAM.Paths.compatiblePrefix_next_conflict`, `Tile.ATAM.Paths.compatiblePrefix_eq_self`,
  `Tile.ATAM.Paths.freshPlacements_eq_nil` — scan facts [PATH3];
  `Tile.ATAM.Paths.takeWhile_true_of_mem`, `Tile.ATAM.Paths.takeWhile_eq_self_of_forall`,
  `Tile.ATAM.Paths.takeWhile_next_false` — list helpers.
* `Tile.ATAM.Paths.scanReplay` — the replay induction behind PATH3.
* `Tile.ATAM.Paths.compatiblePrefix_replay` — PATH3.
* `Tile.ATAM.Paths.conflict_mono`, `Tile.ATAM.Paths.conflict_mono_of_produces` — PATH5.
* Non-vacuity examples in `Tile.ATAM.Paths.Example` (PATH3 on the line system of
  `Tile/ATAM/Paths/Anchored.lean`, with full skipping when replayed over its own output;
  PATH5 on a two-type configuration; PATH3's early-stop branch `F ≠ E` on the two-type line
  system `twoTypeSystem`, replaying `mixedPath` against a produced state).
-/

namespace Tile
namespace ATAM
namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*}

namespace TypedWord



@[simp] theorem asm_nil : asm ([] : TypedWord d PortState) = Configuration.empty := rfl

theorem asm_cons (n : Node d PortState) (w : TypedWord d PortState) :
    asm (n :: w) = Configuration.place (asm w) n.1 n.2 := rfl





/-- On a position-simple word every node is read back exactly. -/
theorem asm_of_mem {w : TypedWord d PortState} (hnd : (positions w).Nodup)
    {n : Node d PortState} (hn : n ∈ w) : asm w n.1 = some n.2 := by
  induction w with
  | nil => simp at hn
  | cons m w ih =>
      rw [positions_cons, List.nodup_cons] at hnd
      rw [asm_cons]
      rcases List.mem_cons.mp hn with rfl | hn
      · exact Configuration.place_same _ _ _
      · have hne : n.1 ≠ m.1 := by
          intro heq
          exact hnd.1 (heq ▸ mem_positions.mpr ⟨n, hn, rfl⟩)
        rw [Configuration.place_of_ne _ _ hne]
        exact ih hnd.2 hn











end TypedWord

open TypedWord

/-! ## PATH3: the scan -/

















/-! ## PATH3: replay -/







/-! ## PATH5: persistent conflict -/









/-! ## Non-vacuity -/

namespace Example













/-! ### PATH3 early stop: a two-type line system -/





















end Example

end Paths
end ATAM
end Tile

end

/- Original source header (imports hoisted; attribution retained):
import Definitions.Def_MW17_defs
import Tile.ATAM.Paths.Compatible
-/
/- Source Lemmas.Profile; source SHA256 e3e088f15f543429ad3c248cfe535df1cdfb35ca4e1bc793ada88f794ce52a89 -/
section
set_option autoImplicit false


/-!
# F15: lines, profile, key with +inf, classes, replay, MIN-DEPTH (ANSWER-d6 §1.3, §1.5, §7)

Definitions only, with the elementary facts that pin them down.  The line `l` is given by its
doubled abscissa `x2` (in the instance `x2 = ell2 S m`, an odd number).

* §1.3 lines: `lam2 x2 ε s` is the doubled abscissa of `λ^ε_s = l + ε (s - 1)`.
* §1.3 profile: `eps x2 P` is the direction of `P`'s lowest glue on `l` (`plus` if there is
  none); `yOn P x2 ∈ WithTop ℤ` is the doubled height `mid2 · 1` of `P`'s lowest glue on the line
  `x2`, `⊤` (= +inf) if there is none; `y x2 P s := yOn P (lam2 x2 (eps x2 P) s)`.  Doubling is
  order-preserving, and only the order of heights is ever used.
* §1.3 key: `key x2 w P = [y_1, ε, y_2, …, y_w]`, compared by `KeyBefore` lexicographically with
  the larger entry earlier (`plus` is coded `1`, `minus` `0`, so `+` is earlier).
* §1.3 class: `InClass x2 P t X` iff `ε(X) = ε(P)` and `y_s(X) = y_s(P)` for `1 ≤ s ≤ t`.
* §1.5 replay: `replayed α E` is the longest prefix of `E` none of whose cells holds a different
  tile in `α` (tiles already present are skipped, the first contradicted tile stops it);
  `replayAsm α E = α + asm(F)`.
* §7 MIN-DEPTH: `MinDepth.stage` with the fixed record choice `rec P = (ε_P, k_P, D_P)` (H4):
  `stage 0 = σ`; at stage `n+1`, if `Live(α_n)` is empty nothing changes; otherwise `L` is the
  first element of `Live(α_n)` (key order, ties by the fixed total order `tie`), `P` an element of least
  depth of `Cand = {P' ∈ Live(α_n) : L ∈ [P']_{t(P')}}`, and `α_{n+1} = replayAsm α_n E_P`.

Consumers (ANSWER-d6 §16): F16 (Claim U, Lemmas T, N, S), F17 (combination theorem).
-/

namespace MW17.Profile

open Tile Tile.ATAM Tile.ATAM.Paths MW17

variable {Label : Type*} [DecidableEq Label]

/-! ## Lines -/





theorem lam2_one (x2 : ℤ) (e : Side) : lam2 x2 e 1 = x2 := by
  simp [lam2]





/-! ## Profile -/







omit [DecidableEq Label] in
/-- Two lowest glues on one line have the same height. -/
theorem mid2_eq_of_visibleGlueOn {P : List (PTile Label)} {x2 : ℤ} {i j : ℕ}
    (hi : VisibleGlueOn P x2 i) (hj : VisibleGlueOn P x2 j) : mid2 P i 1 = mid2 P j 1 := by
  by_cases hij : i = j
  · rw [hij]
  · have h1 := hi.2.2 j hj.1 (Ne.symm hij) hj.2.1
    have h2 := hj.2.2 i hi.1 hij hi.2.1
    omega

omit [DecidableEq Label] in
theorem yOn_eq {P : List (PTile Label)} {x2 : ℤ} {i : ℕ} (hi : VisibleGlueOn P x2 i) :
    yOn P x2 = ((mid2 P i 1 : ℤ) : WithTop ℤ) := by
  have h : ∃ i, VisibleGlueOn P x2 i := ⟨i, hi⟩
  rw [yOn, dif_pos h, mid2_eq_of_visibleGlueOn h.choose_spec hi]





omit [DecidableEq Label] in
theorem y_one (x2 : ℤ) (P : List (PTile Label)) : y x2 P 1 = yOn P x2 := by
  simp [y, lam2_one]

/-! ## Key -/











/-! ## Classes -/











/-! ## Replay (§1.5) -/















/-! ## MIN-DEPTH (§7) -/

namespace MinDepth



















end MinDepth

end MW17.Profile

end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.CurveKit
import lemmas.RepKey
import Lemmas.Profile
-/
/- Source Lemmas.ClaimU; source SHA256 20d87a26f05a5c539ff5688ab276fc0d6886e7979771887762c7e3f3ea8a20c1 -/
section
set_option autoImplicit false


/-!
# F16, Claim U core (ANSWER-d7 §3)

Abstract setting: a simple lattice path `c 0, …, c (len-1)`, glue `p1` (direction `σ`, on the
line `Xl`, height `Yl`, not above the other glues of `c` on `Xl`) and glue `k > p1` (same
direction, on `Xk`, not above the other glues on `Xk`).  The closed curve
`Γ = (Xl, ↑ up to Yl) · c[p1 + ½ .. k + ½] · (Xk, ↓ down to the bottom) · bottom row`
is simple.  The tail `c (k+1), …` avoids `Γ` and starts outside it (corner at `mid g_k`);
a point of a line `X` strictly between `Xl` and `Xk` below every glue of `c[p1..k]` on `X`
is inside (bottom step).  Hence no glue of the tail on `X` lies below those glues: `coreU`.
The joining half-edge `[c k, mid g_k]` is part of `Γ`; only glues `j ≥ k + 1` are claimed
(Q4334 §4.3).
-/

namespace MW17.ClaimU

open Tile Tile.ATAM Tile.Geometry Tile.Geometry.Planar Tile.Geometry.Planar.ClosedWalk
open MW17 MW17.Planar MW17.Curve MW17.Curve.Seg



variable {c : ℕ → MW17.Pos} {len p1 k : ℕ} {σ Xl Yl Xk Yk M : ℤ} {nU nD nB : ℕ}









/-! ### The four pieces in coordinates -/











/-! ### Γ is a simple closed walk -/







/-! ### Points off Γ -/







/-! ### Indexing Γ -/







/-! ### The core -/





/-! ## Claim U for a record (list form)

`E = P[0..k] D°` (`P.take (k + 1) ++ D.dropLast`).  Inputs: R1b (`E` is a path), R1c
(`pos D_0 = pos P_{k+1}`, `|D| ≥ 2`), R1e (`Visible E k`), R2 (`E`'s lowest glue on `l` is `g_l`,
index `p1`), R0/R4 (glue `k` of `P` points the way of `g_l`, its line strictly beyond `l`).
Conclusion: for a line `X` strictly between `l` and the line of glue `k`, `P`'s lowest glue on
`X`, if it is an edge of `P[0..k]`, is also `E`'s lowest glue on `X` (`claimU`).  That the lowest
glue has index in `(p1, k)` is KEY (`MW17.RepKey.after_visible`). -/

section List

variable {Label : Type*} [DecidableEq Label]

omit [DecidableEq Label] in
theorem tl_take_append_le (P Q : List (PTile Label)) {k j : ℕ} (hk : k < P.length) (hj : j ≤ k) :
    tl (P.take (k + 1) ++ Q) j = tl P j := by
  unfold tl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp only [List.length_take]; omega),
    List.getElem?_take_of_lt (by omega)]

omit [DecidableEq Label] in
theorem tl_take_append_gt (P Q : List (PTile Label)) {k j : ℕ} (hk : k < P.length) (hj : k < j) :
    tl (P.take (k + 1) ++ Q) j = tl Q (j - (k + 1)) := by
  unfold tl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp only [List.length_take]; omega)]
  congr 2
  simp only [List.length_take]
  omega

omit [DecidableEq Label] in
theorem tl_dropLast_zero {D : List (PTile Label)} (hD : 2 ≤ D.length) :
    tl D.dropLast 0 = tl D 0 := by
  unfold tl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.dropLast_eq_take,
    List.getElem?_take_of_lt (by omega)]



end List

/-! ## KEY between `l` and the line of glue `k`; Claim U on the profile

`key_order`, `key_between`: KEY^ε (`MW17.RepKey.after_visible`) for a path whose last tile is
strictly highest: glue `k` comes after `g_l` and points the same way, and on every odd line `X`
strictly between, `P` has a lowest glue, with index in `(p1, k)`.  `claimU_yOn`: Claim U in the
profile form, `yOn E X = yOn P X` for every odd `X` from `l` to the line of glue `k`. -/

section Profile

variable {Label : Type*} [DecidableEq Label]

omit [DecidableEq Label] in
theorem visibleGlueOn_of_visible {P : List (PTile Label)} {k : ℕ} (h : Visible P k) :
    VisibleGlueOn P (mid2 P k 0) k :=
  ⟨h.1, rfl, fun j hj hne hjx hlt => h.2.2 j hj hne ⟨hjx, le_of_lt hlt⟩⟩

omit [DecidableEq Label] in
theorem exists_visibleGlueOn {P : List (PTile Label)} {X : ℤ} {j0 : ℕ}
    (hj0 : j0 + 1 < P.length) (hx : mid2 P j0 0 = X) : ∃ g, VisibleGlueOn P X g := by
  classical
  have hs : ((Finset.range (P.length - 1)).filter (fun j => mid2 P j 0 = X)).Nonempty :=
    ⟨j0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hx⟩⟩
  obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image _ (fun j => mid2 P j 1) hs
  rw [Finset.mem_filter, Finset.mem_range] at hg
  refine ⟨g, show g + 1 < P.length by omega, hg.2, fun j hj _ hjx => not_lt.2 ?_⟩
  have hj' : j + 1 < P.length := hj
  exact hmin j (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hjx⟩)



















omit [DecidableEq Label] in
theorem ps_take_append_le (P Q : List (PTile Label)) {k j : ℕ} (hk : k < P.length)
    (hj : j ≤ k) : ps (P.take (k + 1) ++ Q) j = ps P j := by
  unfold ps; rw [tl_take_append_le P Q hk hj]

omit [DecidableEq Label] in
theorem ps_rec_succ {P D : List (PTile Label)} {k : ℕ} (hk : k < P.length)
    (hD2 : 2 ≤ D.length) (hD0 : (tl D 0).1 = ps P (k + 1)) :
    ps (P.take (k + 1) ++ D.dropLast) (k + 1) = ps P (k + 1) := by
  unfold ps
  rw [tl_take_append_gt P _ hk (by omega), Nat.sub_self, tl_dropLast_zero hD2, hD0]
  rfl



end Profile

end MW17.ClaimU

end

/- Original source header (imports hoisted; attribution retained):
import Definitions.Def_MW17_defs
-/
/- Source Lemmas.DSplice; source SHA256 100972991e97a1d981a3c0677bb5fc708766870196cf6ec2b4ce93f82a1d3452 -/
section
set_option autoImplicit false


/-!
# Splices keep a prefix glue visible (D-reduction, Lemma 2 core)

Notes `notes/D-reduction.md`, Lemma 2.  For finite paths `E`, `R` and indices `b`, `x` with
`pos(E_b) = pos(R_x)`, the splice `Y = E_{0..b} · R_{x+1..}` has, edge by edge, the edges of
`E_{0..b}` followed by the edges of `R_{x..}`.  Hence if a glue `glue(E_i E_{i+1})`, `i < b`,
is visible relative to `E` but not relative to `Y`, some edge of `R` with index `≥ x` has
its midpoint on the southward ray of that glue (`hide_in_suffix`).  If moreover `R` agrees
with `E` in positions through `i + 1`, keeps that glue visible, and `i < x`, the splice keeps
it visible (`splice_visible`).
-/

namespace MW17.DSplice

open MW17

variable {Label : Type*}

/-- The splice `E_{0..b} · R_{x+1..}`. -/
def splice (E R : List (PTile Label)) (b x : ℕ) : List (PTile Label) :=
  E.take (b + 1) ++ R.drop (x + 1)

theorem length_splice (E R : List (PTile Label)) (b x : ℕ) (hb : b < E.length) :
    (splice E R b x).length = b + 1 + (R.length - (x + 1)) := by
  simp [splice, List.length_take]
  omega

theorem tl_splice_le (E R : List (PTile Label)) (b x j : ℕ) (hb : b < E.length)
    (hj : j ≤ b) : tl (splice E R b x) j = tl E j := by
  unfold tl splice
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [List.length_take]; omega),
    List.getElem?_take_of_lt (by omega)]

theorem tl_splice_gt (E R : List (PTile Label)) (b x j : ℕ) (hb : b < E.length)
    (hj : b < j) : tl (splice E R b x) j = tl R (x + (j - b)) := by
  unfold tl splice
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp [List.length_take]; omega),
    List.getElem?_drop]
  congr 2
  simp [List.length_take]
  omega

theorem ps_splice_ge (E R : List (PTile Label)) (b x j : ℕ) (hb : b < E.length)
    (hpos : ps E b = ps R x) (hj : b ≤ j) :
    ps (splice E R b x) j = ps R (x + (j - b)) := by
  rcases Nat.eq_or_lt_of_le hj with h | h
  · subst h
    simp only [ps, Nat.sub_self, Nat.add_zero] at hpos ⊢
    rw [tl_splice_le E R b x b hb le_rfl]
    exact hpos
  · unfold ps
    rw [tl_splice_gt E R b x j hb h]

theorem mid2_splice_lt (E R : List (PTile Label)) (b x j : ℕ) (hb : b < E.length)
    (hj : j < b) : mid2 (splice E R b x) j = mid2 E j := by
  unfold mid2 ps
  rw [tl_splice_le E R b x j hb hj.le, tl_splice_le E R b x (j + 1) hb hj]

theorem mid2_splice_ge (E R : List (PTile Label)) (b x j : ℕ) (hb : b < E.length)
    (hpos : ps E b = ps R x) (hj : b ≤ j) :
    mid2 (splice E R b x) j = mid2 R (x + (j - b)) := by
  unfold mid2
  rw [ps_splice_ge E R b x j hb hpos hj, ps_splice_ge E R b x (j + 1) hb hpos (by omega)]
  congr 2
  omega

/-- If `glue(E_i E_{i+1})` (`i < b`) is visible relative to `E` but not relative to the
splice, an edge of `R` of index `≥ x` lies on its southward ray. -/
theorem hide_in_suffix (E R : List (PTile Label)) (b x i : ℕ) (hb : b < E.length)
    (hpos : ps E b = ps R x) (hi : i < b) (hE : Visible E i)
    (hY : ¬ Visible (splice E R b x) i) :
    ∃ j, x ≤ j ∧ HasGlue R j ∧ mid2 R j 0 = mid2 E i 0 ∧ mid2 R j 1 ≤ mid2 E i 1 := by
  obtain ⟨_, hhor, hray⟩ := hE
  have hlen := length_splice E R b x hb
  have hmi : mid2 (splice E R b x) i = mid2 E i := mid2_splice_lt E R b x i hb hi
  have hps0 : ps (splice E R b x) i = ps E i := by
    unfold ps; rw [tl_splice_le E R b x i hb hi.le]
  have hps1 : ps (splice E R b x) (i + 1) = ps E (i + 1) := by
    unfold ps; rw [tl_splice_le E R b x (i + 1) hb hi]
  by_contra hno
  apply hY
  refine ⟨?_, ?_, ?_⟩
  · unfold HasGlue; omega
  · rw [hps0, hps1]; exact hhor
  · intro j hj hji hmid
    rw [hmi] at hmid
    by_cases hjb : j < b
    · rw [mid2_splice_lt E R b x j hb hjb] at hmid
      exact hray j (by unfold HasGlue; omega) hji hmid
    · replace hjb := not_lt.mp hjb
      rw [mid2_splice_ge E R b x j hb hpos hjb] at hmid
      apply hno
      refine ⟨x + (j - b), by omega, ?_, hmid.1, hmid.2⟩
      unfold HasGlue at hj ⊢
      omega

/-- Lemma 2 core: if `R` agrees with `E` in positions through `i + 1`, keeps
`glue(R_i R_{i+1})` visible, and `i < x`, then the splice keeps `glue(E_i E_{i+1})` visible. -/
theorem splice_visible (E R : List (PTile Label)) (b x i : ℕ) (hb : b < E.length)
    (hpos : ps E b = ps R x) (hi : i < b) (hix : i < x)
    (hpre0 : ps R i = ps E i) (hpre1 : ps R (i + 1) = ps E (i + 1))
    (hE : Visible E i) (hR : Visible R i) :
    Visible (splice E R b x) i := by
  by_contra hY
  obtain ⟨j, hxj, hj, h0, h1⟩ := hide_in_suffix E R b x i hb hpos hi hE hY
  have hmid : mid2 R i = mid2 E i := by unfold mid2; rw [hpre0, hpre1]
  exact hR.2.2 j hj (by omega) ⟨by rw [hmid]; exact h0, by rw [hmid]; exact h1⟩

end MW17.DSplice

end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.DSplice
-/
/- Source Lemmas.DLastContact; source SHA256 a639d4fb22d5734da0afe863e8f1d673eb6bf20d4cedb9338a28cc1517995e73 -/
section
set_option autoImplicit false


/-!
# Last-contact splices are paths (D-reduction §5.1, LAST-CONTACT lemma, combinatorial core)

Notes `notes/D-reduction.md` §5.1.  Sections 6 Cases 2/3 turn an exit of a path `R` across
an arc `E_{0..b₀}` of a stored path into a splice `Y = E_{0..b} · R_{x+1..}` at the *last*
contact.  This file proves the two combinatorial facts used there:

* `last_contact_exists`: if `R` meets `E_{0..b₀}` at all, there is a contact `ps R x = ps E b`,
  `b ≤ b₀`, such that no later tile of `R` meets `E_{0..b₀}`;
* `splice_isPath`: at such a contact with equal typed tiles, the splice is again a path
  (consecutive tiles interact, positions are injective).
-/

namespace MW17.DLastContact

open Tile Tile.ATAM MW17 MW17.DSplice

variable {Label : Type*}

theorem ps_splice_le (E R : List (PTile Label)) (b x j : ℕ) (hb : b < E.length)
    (hj : j ≤ b) : ps (splice E R b x) j = ps E j := by
  unfold ps
  rw [tl_splice_le E R b x j hb hj]

theorem ps_splice_gt (E R : List (PTile Label)) (b x j : ℕ) (hb : b < E.length)
    (hj : b < j) : ps (splice E R b x) j = ps R (x + (j - b)) := by
  unfold ps
  rw [tl_splice_gt E R b x j hb hj]

/-- A last contact of `R` with the arc `E_{0..b₀}` exists as soon as some contact exists. -/
theorem last_contact_exists (E R : List (PTile Label)) (b₀ y₀ a₀ : ℕ)
    (hy₀ : y₀ < R.length) (ha₀ : a₀ ≤ b₀) (hc : ps R y₀ = ps E a₀) :
    ∃ x b, y₀ ≤ x ∧ x < R.length ∧ b ≤ b₀ ∧ ps R x = ps E b ∧
      ∀ y a, x < y → y < R.length → a ≤ b₀ → ps R y ≠ ps E a := by
  classical
  let Q : ℕ → Prop := fun y => y < R.length ∧ ∃ a, a ≤ b₀ ∧ ps R y = ps E a
  have hQ0 : Q y₀ := ⟨hy₀, a₀, ha₀, hc⟩
  have hle : y₀ ≤ R.length := le_of_lt hy₀
  have hspec : Q (Nat.findGreatest Q R.length) := Nat.findGreatest_spec hle hQ0
  have hge : y₀ ≤ Nat.findGreatest Q R.length := Nat.le_findGreatest hle hQ0
  obtain ⟨hxl, b, hb, hxb⟩ := hspec
  refine ⟨Nat.findGreatest Q R.length, b, hge, hxl, hb, hxb, ?_⟩
  intro y a hxy hy ha hya
  have hyle : y ≤ R.length := le_of_lt hy
  exact Nat.findGreatest_is_greatest hxy hyle ⟨hy, a, ha, hya⟩

/-- A splice at a last typed contact is a path. -/
theorem splice_isPath [DecidableEq Label] (S : System 2 Label) (E R : List (PTile Label)) (b x : ℕ)
    (hE : IsPath S E) (hR : IsPath S R) (hb : b < E.length) (hx : x < R.length)
    (htl : tl E b = tl R x)
    (hlast : ∀ y a, x < y → y < R.length → a ≤ b → ps R y ≠ ps E a) :
    IsPath S (splice E R b x) := by
  have hlen := length_splice E R b x hb
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [hlen] at hi
    rcases Nat.lt_trichotomy i b with h | h | h
    · rw [tl_splice_le E R b x i hb (le_of_lt h), tl_splice_le E R b x (i + 1) hb (by omega)]
      exact hE.1 i (by omega)
    · subst h
      rw [tl_splice_le E R i x i hb le_rfl, tl_splice_gt E R i x (i + 1) hb (by omega), htl,
        show x + (i + 1 - i) = x + 1 by omega]
      exact hR.1 x (by omega)
    · rw [tl_splice_gt E R b x i hb h, tl_splice_gt E R b x (i + 1) hb (by omega),
        show x + (i + 1 - b) = x + (i - b) + 1 by omega]
      exact hR.1 (x + (i - b)) (by omega)
  · intro i j hi hj hij
    rw [hlen] at hi hj
    rcases le_or_gt i b with h1 | h1 <;> rcases le_or_gt j b with h2 | h2
    · rw [ps_splice_le E R b x i hb h1, ps_splice_le E R b x j hb h2] at hij
      exact hE.2 i j (by omega) (by omega) hij
    · rw [ps_splice_le E R b x i hb h1, ps_splice_gt E R b x j hb h2] at hij
      exact absurd hij.symm (hlast (x + (j - b)) i (by omega) (by omega) h1)
    · rw [ps_splice_gt E R b x i hb h1, ps_splice_le E R b x j hb h2] at hij
      exact absurd hij (hlast (x + (i - b)) j (by omega) (by omega) h2)
    · rw [ps_splice_gt E R b x i hb h1, ps_splice_gt E R b x j hb h2] at hij
      have := hR.2 _ _ (by omega) (by omega) hij
      omega

end MW17.DLastContact

end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.CurveKit
-/
/- Source Lemmas.Escape; source SHA256 5ebac17d48a676a5f9bb3a4115d77052dd55bf34febd5f8be3166cea61e87c12 -/
section
set_option autoImplicit false


/-!
# F16: the escape lemma (Lemma T Step 6, Lemma S (iv) and (LS), in one statement)

A simple closed walk `w` on the doubled lattice, all of it at doubled height `≤ 2h - 2`, with a
step `i0` traversed in direction `σ` (`+1` east, `-1` west) whose closed south ray meets `w` only
at its top (hypothesis of (SR)).  A lattice tail `f 0, …, f n` starts at the corner
`w.vertex (r + 1) = dbl (f 0)`, never touches `w` again (cells `f 1 … f n` and all tail
midpoints are off `w`), and ends at height `≥ h`.  Then the first tail edge leaves `w` on its
`σ`-turn side: for `σ = 1` the direction of the tail edge comes after the outgoing direction of
`w` in the turn order (`tauP`), for `σ = -1` it does not.  Proof: (LP) puts the end of the tail
outside, (G) carries this to the first tail edge, (SR) says that outside is the right side for
`σ = 1` and the left side for `σ = -1`, and (LS) (`side_of_turn`) turns the side into a turn.
Only F14 (`closedWalk_parity` and its corollaries) is used; no Jordan curve theorem.
-/

namespace MW17.Escape

open Tile Tile.Geometry Tile.Geometry.Planar Tile.Geometry.Planar.ClosedWalk
open MW17 MW17.Planar MW17.Curve

theorem escape (w : ClosedWalk) (hs : w.IsSimple) (h : ℤ)
    (hlow : ∀ j ≤ w.length, (w.vertex j).2 ≤ 2 * h - 2)
    {i0 : ℕ} (hi0 : i0 < w.length) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hdir : w.vertex (i0 + 1) = ((w.vertex i0).1 + σ, (w.vertex i0).2))
    (hray : ∀ j ≤ w.length, (w.vertex j).1 = (w.vertex (i0 + 1)).1 →
      (w.vertex (i0 + 1)).2 ≤ (w.vertex j).2)
    {r : ℕ} (hr : r + 1 < w.length)
    (f : ℕ → MW17.Pos) (n : ℕ) (hf0 : dbl (f 0) = w.vertex (r + 1))
    (hstep : ∀ j < n, Nbr (f j) (f (j + 1)))
    (hcell : ∀ j, 1 ≤ j → j ≤ n → ¬ w.Visits (dbl (f j)))
    (hmid : ∀ j < n, ¬ w.Visits (midP (f j) (f (j + 1))))
    (hhigh : h ≤ f n 1) :
    (tauP (w.vertex r - w.vertex (r + 1)) (w.vertex (r + 1 + 1) - w.vertex (r + 1)) <
        tauP (w.vertex r - w.vertex (r + 1)) (midP (f 0) (f 1) - w.vertex (r + 1))) ↔
      σ = 1 := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have := hlow (r + 1) (by omega)
      rw [← hf0] at this
      simp only [dbl] at this
      omega
    · exact hpos
  have hm : ¬ w.Visits (midP (f 0) (f 1)) := hmid 0 hn
  have vpn : w.vertexParity (dbl (f n)) = 0 := side_eq_zero_of_high w h hlow (f n) hhigh
  have along := side_eq_along w (fun t => f (t + 1)) (n - 1)
    (fun t ht => hstep (t + 1) (by omega))
    (fun t ht => hcell (t + 1) (by omega) (by omega))
    (fun t ht => hmid (t + 1) (by omega))
  simp only [show n - 1 + 1 = n by omega, Nat.zero_add] at along
  have st := w.vertexParity_eq_of_unitStep (unitStep_dbl_midP (hstep 0 hn)).2 hm (hcell 1 le_rfl hn)
  have hmstep : UnitStep (w.vertex (r + 1)) (midP (f 0) (f 1)) := by
    rw [← hf0]; exact (unitStep_dbl_midP (hstep 0 hn)).1
  have VPm := vertexParity_eq_leftCell w hmstep hm
  have hL : w.parity (leftCell (w.vertex (r + 1)) (midP (f 0) (f 1))) = 0 := by
    rw [← VPm, st, ← along, vpn]
  have T := side_of_turn w hs hr hmstep
    (fun e => hm ⟨r, by omega, e.symm⟩) (fun e => hm ⟨r + 1 + 1, by omega, e.symm⟩)
  have R := rightParity_eq w hs (i := r + 1) (j := i0) hr hi0
  rcases hσ with rfl | rfl
  · have sr := sr_east w hs hi0 hdir hray
    exact ⟨fun _ => rfl, fun _ => T.1 (by rw [hL, R, sr.1])⟩
  · have sr := sr_west w hs hi0 hdir (by simpa using hray)
    constructor
    · intro ht
      have := T.2 ht
      rw [hL, R, sr.2] at this
      exact absurd this (by decide)
    · intro h1; norm_num at h1

/-- On a lattice cycle `c 0, …, c N = c 0` injective on `[0, N)`, equal cells at indices `≤ N`
have equal indices up to the identification `0 ~ N`. -/
theorem cyc_eq {c : ℕ → MW17.Pos} {N : ℕ} (hcyc : c N = c 0)
    (hinj : ∀ i < N, ∀ j < N, c i = c j → i = j) {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    (e : c a = c b) : a = b ∨ (a = 0 ∧ b = N) ∨ (a = N ∧ b = 0) := by
  rcases Nat.lt_or_ge a N with ha' | ha'
  · rcases Nat.lt_or_ge b N with hb' | hb'
    · exact Or.inl (hinj a ha' b hb' e)
    · rw [show b = N by omega, hcyc] at e
      have := hinj a ha' 0 (by omega) e
      omega
  · rw [show a = N by omega, hcyc] at e
    rcases Nat.lt_or_ge b N with hb' | hb'
    · have := hinj 0 (by omega) b hb' e
      omega
    · omega

/-- The escape lemma for a lattice polygon `c 0, …, c N = c 0` (simple, every cell at height
`≤ h - 1`), whose edge `i0` runs horizontally in direction `σ` with no polygon edge midpoint
below it on its vertical line, and a lattice tail `f` that starts at the corner `c r`, avoids the
polygon afterwards and reaches height `h`: the tail leaves `c r` on the `σ`-turn side. -/
theorem polygon_escape (c : ℕ → MW17.Pos) (N : ℕ) (hN : 3 ≤ N) (hcyc : c N = c 0)
    (hadj : ∀ j < N, Nbr (c j) (c (j + 1)))
    (hinj : ∀ i < N, ∀ j < N, c i = c j → i = j)
    (h : ℤ) (hlow : ∀ j < N, c j 1 ≤ h - 1)
    {i0 : ℕ} (hi0 : i0 < N) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hdir : c (i0 + 1) 0 = c i0 0 + σ) (hhor : c (i0 + 1) 1 = c i0 1)
    (hray : ∀ j < N, c j 0 + c (j + 1) 0 = c i0 0 + c (i0 + 1) 0 →
      c i0 1 + c (i0 + 1) 1 ≤ c j 1 + c (j + 1) 1)
    {r : ℕ} (hr0 : 0 < r) (hr : r < N)
    (f : ℕ → MW17.Pos) (n : ℕ) (hf0 : f 0 = c r)
    (hstep : ∀ j < n, Nbr (f j) (f (j + 1)))
    (hoff : ∀ j, 1 ≤ j → j ≤ n → ∀ i < N, f j ≠ c i)
    (hhigh : h ≤ f n 1) :
    (MW17.tauIndex (c (r - 1) - c r) (c (r + 1) - c r) <
        MW17.tauIndex (c (r - 1) - c r) (f 1 - c r)) ↔ σ = 1 := by
  have hsteps : (arc c 0 (2 * N)).Steps :=
    arc_steps c 0 (2 * N) (fun j _ hj => hadj _ (by omega))
  have hclose : 0 < (arc c 0 (2 * N)).n →
      UnitStep ((arc c 0 (2 * N)).f ((arc c 0 (2 * N)).n - 1)) ((arc c 0 (2 * N)).f 0) := by
    intro _
    have hs := (unitStep_dbl_midP (hadj (N - 1) (by omega))).2
    rw [show N - 1 + 1 = N by omega, hcyc] at hs
    rw [arc_n, arc_f, arc_f, dpt_of_odd (i := N - 1) (show 0 + (2 * N - 1) = 2 * (N - 1) + 1 by omega),
      dpt_of_even (i := 0) (show 0 + 0 = 2 * 0 by omega), show N - 1 + 1 = N by omega, hcyc]
    exact hs
  obtain ⟨w, hw⟩ : ∃ w : ClosedWalk, w = (arc c 0 (2 * N)).close hsteps hclose := ⟨_, rfl⟩
  have hwl : w.length = 2 * N := by subst hw; rfl
  have hwv : ∀ j, j < 2 * N → w.vertex j = dpt c j := by
    intro j hj; subst hw
    rw [Seg.close_vertex (show j < (arc c 0 (2 * N)).n from hj), arc_f, Nat.zero_add]
  have hwvis : ∀ q, w.Visits q ↔ (arc c 0 (2 * N)).Mem q := by
    intro q; subst hw; exact Seg.close_visits (by rw [arc_n]; omega)
  have hwmem : ∀ j, (arc c 0 (2 * N)).Mem (w.vertex j) := by
    intro j; subst hw; exact Seg.close_vertex_mem (by rw [arc_n]; omega) j
  have hws : w.IsSimple := by
    subst hw
    refine Seg.close_isSimple (by rw [arc_n]; omega) ?_
    intro u hu v hv e
    rw [arc_n] at hu hv
    rw [arc_f, arc_f, Nat.zero_add, Nat.zero_add] at e
    rcases dpt_eq c (hadj _ (by omega)) (hadj _ (by omega)) e with
      ⟨i, i', rfl, rfl, e'⟩ | ⟨i, i', rfl, rfl, e' | e'⟩
    · have := hinj i (by omega) i' (by omega) e'; omega
    · have := hinj i (by omega) i' (by omega) e'.1; omega
    · have h1 := cyc_eq hcyc hinj (a := i) (b := i' + 1) (by omega) (by omega) e'.1
      have h2 := cyc_eq hcyc hinj (a := i + 1) (b := i') (by omega) (by omega) e'.2
      omega
  have hcoord : ∀ q, (arc c 0 (2 * N)).Mem q →
      (∃ i < N, q.1 = 2 * c i 0 ∧ q.2 = 2 * c i 1) ∨
      (∃ i < N, q.1 = c i 0 + c (i + 1) 0 ∧ q.2 = c i 1 + c (i + 1) 1) := by
    intro q hq
    rcases arc_pt hq with ⟨i, -, hi, rfl⟩ | ⟨i, -, hi, rfl⟩
    · exact Or.inl ⟨i, by omega, rfl, rfl⟩
    · exact Or.inr ⟨i, by omega, rfl, rfl⟩
  have hlowN : ∀ j ≤ N, c j 1 ≤ h - 1 := by
    intro j hj
    rcases Nat.lt_or_ge j N with hj' | hj'
    · exact hlow j hj'
    · rw [show j = N by omega, hcyc]; exact hlow 0 (by omega)
  have hv1 : (w.vertex (2 * i0 + 1)).1 = c i0 0 + c (i0 + 1) 0 := by
    rw [hwv (2 * i0 + 1) (by omega), dpt_odd]; rfl
  have hv2 : (w.vertex (2 * i0 + 1)).2 = c i0 1 + c (i0 + 1) 1 := by
    rw [hwv (2 * i0 + 1) (by omega), dpt_odd]; rfl
  have E := escape w hws h
    (fun j _ => by
      rcases hcoord _ (hwmem j) with ⟨i, hi, -, e2⟩ | ⟨i, hi, -, e2⟩
      · have := hlowN i (by omega); omega
      · have := hlowN i (by omega); have := hlowN (i + 1) (by omega); omega)
    (i0 := 2 * i0) (by rw [hwl]; omega) hσ
    (by
      rw [hwv (2 * i0 + 1) (by omega), hwv (2 * i0) (by omega), dpt_odd, dpt_even]
      simp only [dbl, midP, Prod.mk.injEq]
      constructor <;> omega)
    (fun j _ hx => by
      rw [hv1] at hx; rw [hv2]
      rcases hcoord _ (hwmem j) with ⟨i, hi, e1, e2⟩ | ⟨i, hi, e1, e2⟩
      · omega
      · rw [e2]; rw [e1] at hx; exact hray i hi hx)
    (r := 2 * r - 1) (by rw [hwl]; omega) f n
    (by rw [show 2 * r - 1 + 1 = 2 * r by omega, hwv (2 * r) (by omega), dpt_even, hf0])
    hstep
    (fun j hj1 hjn hv => by
      rcases hcoord _ ((hwvis _).1 hv) with ⟨i, hi, e1, e2⟩ | ⟨i, hi, e1, e2⟩
      · simp only [dbl] at e1 e2
        exact hoff j hj1 hjn i hi (pos_ext (by omega) (by omega))
      · simp only [dbl] at e1 e2
        have := hadj i hi; rw [nbr_iff] at this; omega)
    (fun j hj hv => by
      rcases hcoord _ ((hwvis _).1 hv) with ⟨i, hi, e1, e2⟩ | ⟨i, hi, e1, e2⟩
      · simp only [midP] at e1 e2
        have := hstep j hj; rw [nbr_iff] at this; omega
      · have e : midP (f j) (f (j + 1)) = midP (c i) (c (i + 1)) := Prod.ext e1 e2
        rcases midP_inj (hstep j hj) (hadj i hi) e with ⟨-, e3⟩ | ⟨-, e3⟩
        · rcases Nat.lt_or_ge (i + 1) N with h1 | h1
          · exact hoff (j + 1) (by omega) (by omega) (i + 1) h1 e3
          · rw [show i + 1 = N by omega, hcyc] at e3
            exact hoff (j + 1) (by omega) (by omega) 0 (by omega) e3
        · exact hoff (j + 1) (by omega) (by omega) i hi e3)
    hhigh
  have v0 : w.vertex (2 * r - 1) = midP (c (r - 1)) (c r) := by
    rw [hwv (2 * r - 1) (by omega), dpt_of_odd (i := r - 1) (by omega),
      show r - 1 + 1 = r by omega]
  have v1 : w.vertex (2 * r - 1 + 1) = dbl (c r) := by
    rw [show 2 * r - 1 + 1 = 2 * r by omega, hwv (2 * r) (by omega), dpt_even]
  have v2 : w.vertex (2 * r - 1 + 1 + 1) = midP (c r) (c (r + 1)) := by
    rw [show 2 * r - 1 + 1 + 1 = 2 * r + 1 by omega, hwv (2 * r + 1) (by omega), dpt_odd]
  rw [v2, v1, v0] at E
  have d0 : Point.ofPosition (c (r - 1) - c r) = midP (c (r - 1)) (c r) - dbl (c r) := by
    ext <;> simp [midP, dbl, Point.ofPosition] <;> ring
  have d1 : Point.ofPosition (c (r + 1) - c r) = midP (c r) (c (r + 1)) - dbl (c r) := by
    ext <;> simp [midP, dbl, Point.ofPosition] <;> ring
  have d2 : Point.ofPosition (f 1 - c r) = midP (f 0) (f 1) - dbl (c r) := by
    rw [hf0]; ext <;> simp [midP, dbl, Point.ofPosition] <;> ring
  rw [tauIndex_eq_tauP, tauIndex_eq_tauP, d0, d1, d2]
  exact E

end MW17.Escape

end

/- Original source header (imports hoisted; attribution retained):
import Definitions.Def_MW17_defs
import Definitions.Def_Tile_ATAM_Transitivity_r3
import Tile.ATAM.Paths.Anchored
-/
/- Source Lemmas.GrowsProduced; source SHA256 0c29bd1143c1337af65dfd6f675b17e7c33150c00dc3362deccdab50061e862b -/
section
set_option autoImplicit false


/-!
# F7: a path that grows from a state is attached tile by tile (ANSWER-d6 §1.1, §1.5)

ANSWER-d6 §1.1: "Q grows from the seed" is `GrowsFrom S seedState Q`, and "such a Q can be
attached to the seed tile by tile in list order".  §10 item 7 asks for exactly this adapter:
`GrowsFrom S S.seedState Q` implies a produced state containing `Q`.  At temperature one
we prove it over an arbitrary legal start state `α` (the form used by the replay of §1.5):
the result `β` is finitely produced from `α`, carries every tile of `Q`, and agrees with `α`
off the cells of `Q`.

Route: a frozen list path (`MW17.IsPath`) is a batch1 typed path (`toTypedPath`); the
`GrowsFrom` data are batch1 anchoring (`anchored_of_growsFrom`); batch1 PATH2
(`Tile.ATAM.Paths.anchored_placementRun`) does the attachment.

Consumers (formalization map, ANSWER-d6 §16): F9 (finiteness of PU), F10, F12, F13
(OUTSIDE outputs contradict the zone F6 once turned into a produced state).
-/

namespace MW17.GrowsProduced

open Tile Tile.ATAM Tile.ATAM.Paths MW17

variable {Label : Type*} [DecidableEq Label]

omit [DecidableEq Label] in
theorem tl_eq_getElem (P : List (PTile Label)) {i : ℕ} (hi : i < P.length) :
    tl P i = P[i] := by
  unfold tl
  exact List.getD_eq_getElem P default hi

/-- Positions of a frozen list path are pairwise distinct. -/
theorem nodup_positions {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) :
    (TypedWord.positions P).Nodup := by
  unfold TypedWord.positions
  rw [List.nodup_iff_injective_get]
  rintro ⟨i, hi⟩ ⟨j, hj⟩ h
  rw [List.length_map] at hi hj
  have h' : ps P i = ps P j := by
    simp only [List.get_eq_getElem, List.getElem_map] at h
    unfold ps
    rw [tl_eq_getElem P hi, tl_eq_getElem P hj]
    exact h
  exact Fin.ext (hP.2 i j hi hj h')

/-- Consecutive tiles of a frozen list path are positive route steps. -/
theorem isChain {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) :
    P.IsChain (PositiveRouteStep S.glue.interactionLaw) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have h := hP.1 i hi
  rw [tl_eq_getElem P (by omega), tl_eq_getElem P hi] at h
  exact h

/-- A nonempty frozen list path as a batch1 typed path with the same node list. -/
def toTypedPath (S : System 2 Label) (P : List (PTile Label)) (hP : IsPath S P)
    (hne : P ≠ []) : TypedPath 2 S.glue.interactionLaw where
  nodes := P
  ne_nil := hne
  simple := ⟨nodup_positions hP, isChain hP⟩

@[simp]
theorem toTypedPath_nodes (S : System 2 Label) (P : List (PTile Label)) (hP : IsPath S P)
    (hne : P ≠ []) : (toTypedPath S P hP hne).nodes = P := rfl











end MW17.GrowsProduced

end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.Escape
-/
/- Source Lemmas.StopGeo; source SHA256 d4e2aad27c972d79b72b846c4b28465e5a4bd30606d96863380b898cd29889ad -/
section
set_option autoImplicit false


/-!
# F16: the geometric core of Lemma S (ANSWER-d8 §6 (ii)-(iv))

`stop_geo`: a lattice path `e[p..u]` whose open part avoids a set `V`, a relation `R` (the edges
of the graph `G_S`) inside `V` joining `e u` to `e p`, everything at height `≤ h - 1`, the edge
`p → p+1` horizontal in direction `σ` with no lower edge midpoint of `e[p..u]` and no `R`-edge
midpoint at or below it on its vertical line.  A simple path `f` that agrees with `e` at `p` and
`p + 1` and ends at height `≥ h` has a last contact `j > p` with the closed curve
`e[p..u] β` (`β` a shortest `R`-chain from `e u` to `e p`): either `f j ∈ V` (case (2)), or
`f j = e r` with `p < r < u` and the tail leaves on the `σ`-turn side (case (1)).  Only F14
(through `polygon_escape`) is used.
-/

namespace MW17.StopGeo

open Tile Tile.Geometry Tile.Geometry.Planar
open MW17 MW17.Planar MW17.Curve MW17.Escape

/-- A relation chain from `a` to `b` of least length is injective. -/
theorem exists_simple_chain {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) :
    ∃ (n : ℕ) (β : ℕ → α), β 0 = a ∧ β n = b ∧ (∀ j < n, R (β j) (β (j + 1))) ∧
      ∀ i ≤ n, ∀ j ≤ n, β i = β j → i = j := by
  classical
  have hex : ∃ n, ∃ β : ℕ → α, β 0 = a ∧ β n = b ∧ ∀ j < n, R (β j) (β (j + 1)) := by
    induction h with
    | refl => exact ⟨0, fun _ => a, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | @tail b' c' _ hbc ih =>
      obtain ⟨n, β, h0, hn, hs⟩ := ih
      refine ⟨n + 1, fun j => if j ≤ n then β j else c', by simp [h0], by simp, ?_⟩
      intro j hj
      by_cases hjn : j < n
      · simp only [show j ≤ n by omega, show j + 1 ≤ n by omega, ↓reduceIte]
        exact hs j hjn
      · have hjn' : j = n := by omega
        rw [hjn']
        simp only [le_refl, Nat.not_succ_le_self, ↓reduceIte]
        rw [hn]; exact hbc
  refine ⟨Nat.find hex, ?_⟩
  obtain ⟨β, h0, hn, hs⟩ := Nat.find_spec hex
  refine ⟨β, h0, hn, hs, ?_⟩
  have key : ∀ i j, i < j → j ≤ Nat.find hex → β i ≠ β j := by
    intro i j hij hj e
    have hlt : Nat.find hex - (j - i) < Nat.find hex := by omega
    apply Nat.find_min hex hlt
    refine ⟨fun k => if k ≤ i then β k else β (k + (j - i)), by simp [h0], ?_, ?_⟩
    · by_cases hc : Nat.find hex - (j - i) ≤ i
      · simp only [hc, ↓reduceIte]
        rw [show Nat.find hex - (j - i) = i by omega, e, show j = Nat.find hex by omega, hn]
      · simp only [hc, ↓reduceIte]
        rw [show Nat.find hex - (j - i) + (j - i) = Nat.find hex by omega, hn]
    · intro k hk
      by_cases hki : k < i
      · simp only [show k ≤ i by omega, show k + 1 ≤ i by omega, ↓reduceIte]
        exact hs k (by omega)
      · by_cases hki' : k = i
        · rw [hki']
          simp only [le_refl, Nat.not_succ_le_self, ↓reduceIte]
          rw [e, show i + 1 + (j - i) = j + 1 by omega]
          exact hs j (by omega)
        · simp only [show ¬ (k ≤ i) by omega, show ¬ (k + 1 ≤ i) by omega, ↓reduceIte]
          rw [show k + 1 + (j - i) = k + (j - i) + 1 by omega]
          exact hs _ (by omega)
  intro i hi j hj e
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd e (key i j hij hj)
  · exact hij
  · exact absurd e.symm (key j i hij hi)

theorem stop_geo (e : ℕ → MW17.Pos) {p u : ℕ} (hpu : p < u)
    (hadjE : ∀ j, p ≤ j → j < u → Nbr (e j) (e (j + 1)))
    (hinjE : ∀ i, p ≤ i → i ≤ u → ∀ j, p ≤ j → j ≤ u → e i = e j → i = j)
    (V : Set MW17.Pos) (R : MW17.Pos → MW17.Pos → Prop)
    (hRn : ∀ x y, R x y → Nbr x y) (hRV : ∀ x y, R x y → x ∈ V ∧ y ∈ V)
    (hconn : Relation.ReflTransGen R (e u) (e p))
    (hEV : ∀ j, p < j → j < u → e j ∉ V)
    (h : ℤ) (hlowE : ∀ j, p ≤ j → j ≤ u → e j 1 ≤ h - 1) (hlowV : ∀ x ∈ V, x 1 ≤ h - 1)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hdir : e (p + 1) 0 = e p 0 + σ) (hhor : e (p + 1) 1 = e p 1)
    (hrayE : ∀ j, p ≤ j → j < u → e j 0 + e (j + 1) 0 = e p 0 + e (p + 1) 0 →
      e p 1 + e (p + 1) 1 ≤ e j 1 + e (j + 1) 1)
    (hrayR : ∀ x y, R x y → x 0 + y 0 = e p 0 + e (p + 1) 0 →
      e p 1 + e (p + 1) 1 < x 1 + y 1)
    (f : ℕ → MW17.Pos) (n : ℕ) (hpn : p + 1 ≤ n) (hfe : f p = e p)
    (hfe1 : f (p + 1) = e (p + 1))
    (hstep : ∀ j < n, Nbr (f j) (f (j + 1)))
    (hfinj : ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j)
    (hhigh : h ≤ f n 1) :
    ∃ j, p + 1 ≤ j ∧ j < n ∧
      (∀ j', j < j' → j' ≤ n → ∀ i, p ≤ i → i ≤ u → f j' ≠ e i) ∧
      (f j ∈ V ∨ ∃ r, p < r ∧ r < u ∧ f j = e r ∧
        (MW17.tauIndex (e (r - 1) - e r) (e (r + 1) - e r) <
            MW17.tauIndex (e (r - 1) - e r) (f (j + 1) - e r) ↔ σ = 1)) := by
  classical
  obtain ⟨nb, β, hb0, hbn, hbs, hbinj⟩ := exists_simple_chain hconn
  have hnb : 1 ≤ nb := by
    rcases Nat.eq_zero_or_pos nb with h0 | h0
    · rw [h0] at hbn
      have := hinjE u (by omega) le_rfl p le_rfl (by omega) (hb0.symm.trans hbn)
      omega
    · exact h0
  have hbV : ∀ i ≤ nb, β i ∈ V := by
    intro i hi
    rcases Nat.lt_or_ge i nb with hi' | hi'
    · exact (hRV _ _ (hbs i hi')).1
    · have := (hRV _ _ (hbs (nb - 1) (by omega))).2
      rwa [show nb - 1 + 1 = i by omega] at this
  obtain ⟨c, hc⟩ : ∃ c : ℕ → MW17.Pos,
      c = fun j => if j < u - p then e (p + j) else β (j - (u - p)) := ⟨_, rfl⟩
  have hcE : ∀ j ≤ u - p, c j = e (p + j) := by
    intro j hj
    rw [hc]
    by_cases hj' : j < u - p
    · simp only [hj', ↓reduceIte]
    · simp only [hj', ↓reduceIte]
      rw [show j - (u - p) = 0 by omega, hb0, show p + j = u by omega]
  have hcB : ∀ j, u - p ≤ j → c j = β (j - (u - p)) := by
    intro j hj
    rw [hc]
    simp only [show ¬ j < u - p by omega, ↓reduceIte]
  have hN : 3 ≤ u - p + nb := by
    by_contra hcon
    have h1 : u = p + 1 := by omega
    have hr := hbs 0 (by omega)
    rw [hb0, show (0 : ℕ) + 1 = nb by omega, hbn, h1] at hr
    have := hrayR _ _ hr (by ring)
    omega
  have hcyc : c (u - p + nb) = c 0 := by
    rw [hcB (u - p + nb) (by omega), hcE 0 (by omega), show u - p + nb - (u - p) = nb by omega,
      hbn, Nat.add_zero]
  have hadj : ∀ j < u - p + nb, Nbr (c j) (c (j + 1)) := by
    intro j hj
    rcases Nat.lt_or_ge j (u - p) with hj' | hj'
    · rw [hcE j (by omega), hcE (j + 1) (by omega), show p + (j + 1) = p + j + 1 by omega]
      exact hadjE _ (by omega) (by omega)
    · rw [hcB j hj', hcB (j + 1) (by omega), show j + 1 - (u - p) = j - (u - p) + 1 by omega]
      exact hRn _ _ (hbs _ (by omega))
  have hinj : ∀ i < u - p + nb, ∀ j < u - p + nb, c i = c j → i = j := by
    have mixed : ∀ i < u - p, ∀ j, u - p ≤ j → j < u - p + nb → c i ≠ c j := by
      intro i hi j hj1 hj2 hij
      rw [hcE i (by omega), hcB j hj1] at hij
      rcases Nat.eq_zero_or_pos i with hi0 | hi0
      · rw [hi0, Nat.add_zero, ← hbn] at hij
        have := hbinj _ le_rfl _ (by omega) hij
        omega
      · exact hEV (p + i) (by omega) (by omega) (by rw [hij]; exact hbV _ (by omega))
    intro i hi j hj hij
    rcases Nat.lt_or_ge i (u - p) with hi' | hi' <;>
      rcases Nat.lt_or_ge j (u - p) with hj' | hj'
    · rw [hcE i (by omega), hcE j (by omega)] at hij
      have := hinjE _ (by omega) (by omega) _ (by omega) (by omega) hij
      omega
    · exact absurd hij (mixed i hi' j hj' hj)
    · exact absurd hij.symm (mixed j hj' i hi' hi)
    · rw [hcB i hi', hcB j hj'] at hij
      have := hbinj _ (by omega) _ (by omega) hij
      omega
  have hlowc : ∀ j < u - p + nb, c j 1 ≤ h - 1 := by
    intro j hj
    rcases Nat.lt_or_ge j (u - p) with hj' | hj'
    · rw [hcE j (by omega)]; exact hlowE _ (by omega) (by omega)
    · rw [hcB j hj']; exact hlowV _ (hbV _ (by omega))
  have hc0 : c 0 = e p := by rw [hcE 0 (by omega), Nat.add_zero]
  have hc1 : c 1 = e (p + 1) := hcE 1 (by omega)
  have hray : ∀ j < u - p + nb, c j 0 + c (j + 1) 0 = c 0 0 + c (0 + 1) 0 →
      c 0 1 + c (0 + 1) 1 ≤ c j 1 + c (j + 1) 1 := by
    intro j hj hx
    rw [Nat.zero_add, hc0, hc1] at hx ⊢
    rcases Nat.lt_or_ge j (u - p) with hj' | hj'
    · rw [hcE j (by omega), hcE (j + 1) (by omega), show p + (j + 1) = p + j + 1 by omega]
        at hx ⊢
      exact hrayE _ (by omega) (by omega) hx
    · rw [hcB j hj', hcB (j + 1) (by omega), show j + 1 - (u - p) = j - (u - p) + 1 by omega]
        at hx ⊢
      exact le_of_lt (hrayR _ _ (hbs _ (by omega)) hx)
  obtain ⟨jj, hjj⟩ : ∃ jj, jj = Nat.findGreatest (fun j' => ∃ i < u - p + nb, f j' = c i) n :=
    ⟨_, rfl⟩
  have hPp1 : ∃ i < u - p + nb, f (p + 1) = c i := ⟨1, by omega, by rw [hc1, hfe1]⟩
  have hjj1 : p + 1 ≤ jj := by rw [hjj]; exact Nat.le_findGreatest hpn hPp1
  have hjjn : jj ≤ n := by rw [hjj]; exact Nat.findGreatest_le n
  have hPjj : ∃ i < u - p + nb, f jj = c i := by
    rw [hjj]; exact Nat.findGreatest_spec (P := fun j' => ∃ i < u - p + nb, f j' = c i) hpn hPp1
  have hafter : ∀ j', jj < j' → j' ≤ n → ∀ i < u - p + nb, f j' ≠ c i := by
    intro j' h1 h2 i hi e'
    rw [hjj] at h1
    exact Nat.findGreatest_is_greatest h1 h2 ⟨i, hi, e'⟩
  obtain ⟨i, hi, e'⟩ := hPjj
  have hjjlt : jj < n := by
    rcases Nat.lt_or_ge jj n with h' | h'
    · exact h'
    · have := hlowc i hi
      rw [← e', show jj = n by omega] at this
      omega
  refine ⟨jj, hjj1, hjjlt, fun j' h1 h2 i' hi1 hi2 e'' => hafter j' h1 h2 (i' - p) (by omega)
    (by rw [e'', hcE (i' - p) (by omega), show p + (i' - p) = i' by omega]), ?_⟩
  rcases Nat.lt_or_ge i (u - p) with hi' | hi'
  · rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · rw [hi0, hc0, ← hfe] at e'
      have := hfinj _ hjjn _ (by omega) e'
      omega
    · right
      refine ⟨p + i, by omega, by omega, by rw [e', hcE i (by omega)], ?_⟩
      obtain ⟨g, hg⟩ : ∃ g : ℕ → MW17.Pos, g = fun t => f (jj + t) := ⟨_, rfl⟩
      have hg' : ∀ t, g t = f (jj + t) := fun t => by rw [hg]
      have E := polygon_escape c (u - p + nb) hN hcyc hadj hinj h hlowc (i0 := 0) (by omega) hσ
        (by rw [hc0, hc1]; exact hdir) (by rw [hc0, hc1]; exact hhor) hray hi0 (by omega)
        g (n - jj) (by rw [hg', Nat.add_zero, e'])
        (fun t ht => by
          rw [hg', hg', show jj + (t + 1) = jj + t + 1 by omega]; exact hstep _ (by omega))
        (fun t ht1 ht2 i'' hi'' => by rw [hg']; exact hafter _ (by omega) (by omega) i'' hi'')
        (by rw [hg', show jj + (n - jj) = n by omega]; exact hhigh)
      rw [hcE (i - 1) (by omega), hcE i (by omega), hcE (i + 1) (by omega), hg',
        show p + (i - 1) = p + i - 1 by omega, show p + (i + 1) = p + i + 1 by omega] at E
      exact E
  · left
    rw [e', hcB i hi']
    exact hbV _ (by omega)

end MW17.StopGeo

end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.DLastContact
-/
/- Source Lemmas.SP; source SHA256 82ae1e380d79a819ac9e619ad314b9b5326e0e3b5aa7c53782caa3d01e18c8ff -/
section
set_option autoImplicit false


/-!
# F16: the splice fact (SP), statement S8 of ANSWER-d8 §18, bounded form

`F` low and grown from the seed, `Y ∈ PU`, `Y_b = F_v` as tiles, and no cell of `Y[b+1..]` is a
cell of `F[0..v]`: then `F[0..v] Y[b+1..] ∈ PU` (`sp_mem_PU`), and `b + 1 < |Y|` (`sp_succ_lt`).
The bounds `v < |F|`, `b < |Y|` are needed (Q4334: without them the statement is false for the
frozen accessor `tl = getD`).
-/

namespace MW17.SP

open Tile Tile.ATAM MW17 MW17.DSplice MW17.DLastContact

variable {Label : Type*} [DecidableEq Label]

omit [DecidableEq Label] in
theorem tl_mem {P : List (PTile Label)} {i : ℕ} (hi : i < P.length) : tl P i ∈ P := by
  unfold tl
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem sp_succ_lt {S : System 2 Label} {m : ℕ+} {F Y : List (PTile Label)} {v b : ℕ}
    (hlow : NowhereHSuccessful m F) (hY : HSuccessful S m Y) (hv : v < F.length)
    (hb : b < Y.length) (heq : tl Y b = tl F v) : b + 1 < Y.length := by
  have h1 : ps Y b 1 ≠ hHeight m := by
    unfold ps; rw [heq]; exact hlow _ (tl_mem hv)
  have h2 := hY.2 b hb
  by_contra h
  exact h1 (h2.2 (by omega))

/-- **S8 (SP)**, bounded form. -/
theorem sp_mem_PU {S : System 2 Label} {m : ℕ+} {F Y : List (PTile Label)} {v b : ℕ}
    (hF : GrowsFrom S S.seedState F) (hlow : NowhereHSuccessful m F)
    (hY : HSuccessful S m Y) (hv : v < F.length) (hb : b < Y.length)
    (heq : tl Y b = tl F v)
    (hdisj : ∀ y a, b < y → y < Y.length → a ≤ v → ps Y y ≠ ps F a) :
    HSuccessful S m (F.take (v + 1) ++ Y.drop (b + 1)) := by
  have hb1 := sp_succ_lt hlow hY hv hb heq
  have hQ : F.take (v + 1) ++ Y.drop (b + 1) = splice F Y v b := rfl
  rw [hQ]
  have hlen := length_splice F Y v b hv
  obtain ⟨hFp, -, hFvac, hFanc, hFinv⟩ := hF
  obtain ⟨⟨hYp, -, hYvac, -, hYinv⟩, hYh⟩ := hY
  have hmem : ∀ a ∈ splice F Y v b, a ∈ F ∨ a ∈ Y := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact Or.inl (List.mem_of_mem_take h)
    · exact Or.inr (List.mem_of_mem_drop h)
  refine ⟨⟨splice_isPath S F Y v b hFp hYp hv hb heq.symm hdisj, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h
    have := congrArg List.length h
    rw [hlen, List.length_nil] at this
    omega
  · intro a ha
    rcases hmem a ha with h | h
    · exact hFvac a h
    · exact hYvac a h
  · obtain ⟨q, t, h1, h2⟩ := hFanc
    exact ⟨q, t, h1, by rw [tl_splice_le F Y v b 0 hv (Nat.zero_le _)]; exact h2⟩
  · intro a ha
    rcases hmem a ha with h | h
    · exact hFinv a h
    · exact hYinv a h
  · intro i hi
    rw [hlen] at hi ⊢
    rcases Nat.lt_or_ge v i with hiv | hiv
    · have := hYh (b + (i - v)) (by omega)
      unfold ps at this ⊢
      rw [tl_splice_gt F Y v b i hv hiv, this]
      constructor <;> intro h <;> omega
    · unfold ps
      rw [tl_splice_le F Y v b i hv hiv]
      have := hlow _ (tl_mem (show i < F.length by omega))
      constructor
      · intro h; exact absurd h this
      · intro h; omega

end MW17.SP

end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.StopGeo
import Lemmas.ClaimU
import Lemmas.Record
import Lemmas.SP
-/
/- Source Lemmas.SPrep; source SHA256 3296f9717daa033834acd2a63359e85a2607c29fa99a95bf91ebf7c269d3397c -/
section
set_option autoImplicit false


/-!
# F16: facts about records used by Lemmas S, T, N (ANSWER-d8 §6, §18.2 S9-S12)

* glues of a path are determined by their midpoints (`glue_eq`); the lowest glue on a line is
  unique and strictly below every other glue on the line (`lowest_unique`, `lowest_lt`);
* `eps x2 P = R.s` for a record (`rec_eps`);
* the record prefix `E = P[0..k] D°` is low (`grows_low`), the lowest `l`-glue of `P` is that of
  `E` (`rec_p1`);
* `rec_line`: for `1 ≤ s ≤ t_P`, `P` has a lowest glue `p ≤ k` on `λ^ε_s`, it is also `E`'s lowest
  glue there, it points `ε`-ward, it lies after the lowest `l`-glue when `s ≥ 2`, and
  `y_s(P)` is its height (Claim U and KEY^ε);
* `rec_clear_line`: no seed edge crosses `λ^ε_s`, `s ≤ t_P` (R4w).
-/

namespace MW17.SPrep

open Tile Tile.ATAM Tile.Geometry Tile.Geometry.Planar
open MW17 MW17.Planar MW17.Curve MW17.ClaimU

variable {Label : Type*} [DecidableEq Label]

/-! ## Glues of a path -/

theorem glue_eq {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) {i j : ℕ}
    (hi : i + 1 < P.length) (hj : j + 1 < P.length)
    (h0 : mid2 P i 0 = mid2 P j 0) (h1 : mid2 P i 1 = mid2 P j 1) : i = j := by
  have e : midP (ps P i) (ps P (i + 1)) = midP (ps P j) (ps P (j + 1)) := by
    rw [midP_eq_iff_mid2, midP_eq_iff_mid2, h0, h1]
  rcases midP_inj (nbr_of_isPath hP hi) (nbr_of_isPath hP hj) e with ⟨a, -⟩ | ⟨a, b⟩
  · exact hP.2 i j (by omega) (by omega) a
  · have e1 := hP.2 i (j + 1) (by omega) (by omega) a
    have e2 := hP.2 (i + 1) j (by omega) (by omega) b
    omega

omit [DecidableEq Label] in
theorem lowest_le {P : List (PTile Label)} {X : ℤ} {p j : ℕ} (hp : VisibleGlueOn P X p)
    (hj : j + 1 < P.length) (hjX : mid2 P j 0 = X) : mid2 P p 1 ≤ mid2 P j 1 := by
  by_cases h : j = p
  · subst h; exact le_rfl
  · exact not_lt.1 (hp.2.2 j hj h hjX)

theorem lowest_lt {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) {X : ℤ}
    {p j : ℕ} (hp : VisibleGlueOn P X p) (hj : j + 1 < P.length) (hjX : mid2 P j 0 = X)
    (hne : j ≠ p) : mid2 P p 1 < mid2 P j 1 := by
  rcases lt_or_eq_of_le (lowest_le hp hj hjX) with h | h
  · exact h
  · exact absurd (glue_eq hP hj hp.1 (by rw [hp.2.1, hjX]) h.symm) hne

theorem lowest_unique {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) {X : ℤ}
    {p q : ℕ} (hp : VisibleGlueOn P X p) (hq : VisibleGlueOn P X q) : p = q := by
  by_contra hne
  have h1 := lowest_lt hP hp hq.1 hq.2.1 (Ne.symm hne)
  have h2 := lowest_lt hP hq hp.1 hp.2.1 hne
  omega

/-- A glue of a path on an odd vertical line is horizontal. -/
theorem horiz_of_odd {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) {j : ℕ}
    (hj : j + 1 < P.length) (hodd : mid2 P j 0 % 2 = 1) :
    ps P (j + 1) 1 = ps P j 1 ∧ (ps P (j + 1) 0 = ps P j 0 + 1 ∨ ps P (j + 1) 0 = ps P j 0 - 1) := by
  have hn := (nbr_iff _ _).1 (nbr_of_isPath hP hj)
  have hm : mid2 P j 0 = ps P j 0 + ps P (j + 1) 0 := rfl
  omega

omit [DecidableEq Label] in
theorem outputDir_coords {P : List (PTile Label)} {i : ℕ} {s : Side} (h : OutputDir P i s.dir) :
    ps P (i + 1) 0 = ps P i 0 + Profile.sign s ∧ ps P (i + 1) 1 = ps P i 1 := by
  obtain ⟨-, h⟩ := h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  cases s <;>
    simp only [Side.dir, Profile.sign, Position.translate_apply, east_step_zero, east_step_one,
      west_step_zero, west_step_one] at h0 h1 ⊢ <;> omega





theorem ell2_odd (S : System 2 Label) (m : ℕ+) : ell2 S m % 2 = 1 := by
  unfold ell2
  generalize ((S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 2 * (m : ℤ)) = a
  omega

/-! ## Low paths -/

theorem grows_low {S : System 2 Label} {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m) {F : List (PTile Label)}
    (hF : GrowsFrom S S.seedState F) (hlow : NowhereHSuccessful m F) :
    ∀ i, i < F.length → ps F i 1 < hHeight m := by
  obtain ⟨hpath, -, -, ⟨q, t, hq, hint⟩, -⟩ := hF
  intro i
  induction i with
  | zero =>
    intro hi
    have hq' : S.seed q ≠ none := by
      intro h
      have h' : S.seedState.1 q = none := h
      rw [h'] at hq
      cases hq
    have h1 := hbelow q hq'
    have hn := (nbr_iff _ _).1 (nbr_of_interacts hint)
    have h2 := hlow _ (SP.tl_mem hi)
    have h3 : ps F 0 = (tl F 0).1 := rfl
    simp only at hn
    rw [← h3] at hn h2
    omega
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := hlow _ (SP.tl_mem hi)
    have hn := (nbr_iff _ _).1 (nbr_of_isPath hpath hi)
    have h3 : ps F (i + 1) = (tl F (i + 1)).1 := rfl
    rw [← h3] at h2
    omega

theorem hsucc_top {S : System 2 Label} {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m) {P : List (PTile Label)}
    (hP : HSuccessful S m P) :
    ∀ i, i + 1 < P.length → ps P i 1 < ps P (P.length - 1) 1 := by
  have hlast : ps P (P.length - 1) 1 = hHeight m := by
    have hne : P ≠ [] := hP.1.2.1
    have hl : 0 < P.length := List.length_pos_of_ne_nil hne
    exact (hP.2 (P.length - 1) (by omega)).2 (by omega)
  have hlow : ∀ i, i + 1 < P.length → ps P i 1 < hHeight m := by
    obtain ⟨⟨hpath, -, -, ⟨q, t, hq, hint⟩, -⟩, hh⟩ := hP
    intro i
    induction i with
    | zero =>
      intro hi
      have hq' : S.seed q ≠ none := by
        intro h
        have h' : S.seedState.1 q = none := h
        rw [h'] at hq
        cases hq
      have h1 := hbelow q hq'
      have hn := (nbr_iff _ _).1 (nbr_of_interacts hint)
      have h2 : ps P 0 1 ≠ hHeight m := fun e => by
        have := (hh 0 (by omega)).1 e
        omega
      have h3 : ps P 0 = (tl P 0).1 := rfl
      simp only at hn
      rw [← h3] at hn
      omega
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 : ps P (i + 1) 1 ≠ hHeight m := fun e => by
        have := (hh (i + 1) (by omega)).1 e
        omega
      have hn := (nbr_iff _ _).1 (nbr_of_isPath hpath (i := i) (by omega))
      omega
  intro i hi
  rw [hlast]
  exact hlow i hi

/-! ## Records -/

section Rec

variable {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} (R : Record S m P)

include R in
theorem rec_hsucc : HSuccessful S m P := R.encl.1

theorem rec_kP : R.k + 1 < P.length := R.encl.2.2.1



theorem rec_grows : GrowsFrom S S.seedState (P.take (R.k + 1) ++ R.D.dropLast) :=
  R.encl.2.2.2.2.2.2.2.1

theorem rec_path : IsPath S (P.take (R.k + 1) ++ R.D.dropLast) := (rec_grows R).1

theorem rec_D0 : ps R.D 0 = ps P (R.k + 1) := R.encl.2.2.2.2.2.2.2.2.1

theorem rec_visE : Visible (P.take (R.k + 1) ++ R.D.dropLast) R.k :=
  R.encl.2.2.2.2.2.2.2.2.2.2.1

theorem rec_visP : Visible P R.k := R.cut.1.1

theorem rec_len : (P.take (R.k + 1) ++ R.D.dropLast).length = R.k + 1 + (R.D.length - 1) := by
  have := rec_kP R
  simp only [List.length_append, List.length_take, List.length_dropLast]
  omega



theorem rec_ps_le {i : ℕ} (hi : i ≤ R.k) : ps (P.take (R.k + 1) ++ R.D.dropLast) i = ps P i :=
  ps_take_append_le P _ (by have := rec_kP R; omega) hi

theorem rec_ps_succ (hD2 : 2 ≤ R.D.length) :
    ps (P.take (R.k + 1) ++ R.D.dropLast) (R.k + 1) = ps P (R.k + 1) :=
  ps_rec_succ (by have := rec_kP R; omega) hD2 (rec_D0 R)



theorem rec_p1 : ∃ p1, VisibleGlueOn P (ell2 S m) p1 ∧ OutputDir P p1 R.s.dir ∧
    VisibleGlueOn (P.take (R.k + 1) ++ R.D.dropLast) (ell2 S m) p1 := by
  obtain ⟨v, hv, hd⟩ := R.vis
  obtain ⟨v', hv', hE⟩ := R.same
  have := lowest_unique (rec_hsucc R).1.1 hv hv'
  subst this
  exact ⟨v, hv, hd, hE⟩

theorem rec_k_odd : mid2 P R.k 0 % 2 = 1 := by
  have hv := rec_visP R
  have hn := (nbr_iff _ _).1 (nbr_of_isPath (rec_hsucc R).1.1 (i := R.k) hv.1)
  have h1 := hv.2.1
  have hm : mid2 P R.k 0 = ps P R.k 0 + ps P (R.k + 1) 0 := rfl
  omega

/-- The side of the line of glue `k`: `0 < sign ε · (mid2 P k 0 - x2)`. -/
theorem rec_beyond : 0 < Profile.sign R.s * (mid2 P R.k 0 - ell2 S m) := by
  obtain ⟨s, k, D, vis, encl, low, same, turn, cut, full, clear⟩ := R
  have hc := cut.2
  cases s <;> simp only [Profile.sign] at hc ⊢ <;> omega









end Rec

end MW17.SPrep

end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.SPrep
import Lemmas.GrowsProduced
-/
/- Source Lemmas.SKey; source SHA256 46ffaa4f8d875e604135b922a1a250471d3f055936b6debbf19c31ba267b4dcc -/
section
set_option autoImplicit false


/-!
# F16: key order and splices into `Live(α)` (ANSWER-d8 §6, §7; S8, S12 of §18.2)

* `lex_irrefl`, `lex_asymm`, `lex_of_diff`: the lexicographic order of keys (larger entry
  earlier) is a strict order, and a first strict difference decides it;
* `not_live`: a live path is never strictly earlier in key order than the first live path `L`;
* `keyBefore_of_profile`: if `L ∈ [P]_t` and `Q` agrees with `P` on `y_1, …, y_{r-1}` (and on `ε`
  when `r ≥ 2`) and has `y_r(Q) > y_r(P)`, `r ≤ t ≤ w`, then `Q` is earlier than `L`;
* `le_yOn`, `lt_yOn`: lower bounds for `y` from lower bounds of all glues on a line;
* prefixes of grown paths grow (`grows_prefix`);
* `splice_live`: `F[0..v] Y[b+1..] ∈ Live(α)` when `asm(F) ⊆ α`, `Y ∈ Live(α)` (S8);
* `tile_eq_of_pos`, `tile_eq_replay`: a path compatible with an assembly holds its tiles.
-/

namespace MW17.SKey

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry MW17 MW17.Profile

variable {Label : Type*} [DecidableEq Label]

/-! ## Lexicographic order -/







/-! ## Key entries -/











/-! ## Bounds for `y` -/





/-! ## Prefixes -/

omit [DecidableEq Label] in
theorem tl_prefix {F T : List (PTile Label)} {i : ℕ} (hi : i < F.length) :
    tl (F ++ T) i = tl F i := by
  unfold tl
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi,
    List.getElem_append_left hi]

omit [DecidableEq Label] in
theorem ps_prefix {F T : List (PTile Label)} {i : ℕ} (hi : i < F.length) :
    ps (F ++ T) i = ps F i := by
  unfold ps; rw [tl_prefix hi]



theorem isPath_prefix {S : System 2 Label} {F T : List (PTile Label)} (hE : IsPath S (F ++ T)) :
    IsPath S F := by
  refine ⟨fun i hi => ?_, fun i j hi hj h => ?_⟩
  · have := hE.1 i (by simp; omega)
    rwa [tl_prefix (by omega), tl_prefix hi] at this
  · apply hE.2 i j (by simp; omega) (by simp; omega)
    rwa [ps_prefix hi, ps_prefix hj]





/-! ## Splices into `Live(α)` -/

omit [DecidableEq Label] in
/-- A path with no conflict with `α` holds the tiles of `α` at its cells. -/
theorem tile_eq_of_pos {α : RawAssembly 2 (GluePort Label)} {Y : List (PTile Label)}
    (hY : ¬ ConflictsWith Y α) {b : ℕ} (hb : b < Y.length) {a : PTile Label}
    (ha : α a.1 = some a.2) (hpos : ps Y b = a.1) : tl Y b = a := by
  by_contra hne
  apply hY
  refine ⟨tl Y b, SP.tl_mem hb, a.2, ?_, fun h => hne (Prod.ext hpos h.symm)⟩
  show α (ps Y b) = _
  rw [hpos]; exact ha







/-! ## `y` and lowest glues -/

omit [DecidableEq Label] in
theorem yOn_le_glue {P : List (PTile Label)} {X : ℤ} {j : ℕ} (hj : j + 1 < P.length)
    (hjX : mid2 P j 0 = X) : yOn P X ≤ ((mid2 P j 1 : ℤ) : WithTop ℤ) := by
  obtain ⟨g, hg⟩ := ClaimU.exists_visibleGlueOn hj hjX
  rw [yOn_eq hg]
  exact WithTop.coe_le_coe.2 (SPrep.lowest_le hg hj hjX)





theorem hsucc_last {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (hP : HSuccessful S m P) : 0 < P.length ∧ ps P (P.length - 1) 1 = hHeight m := by
  have hl : 0 < P.length := List.length_pos_of_ne_nil hP.1.2.1
  exact ⟨hl, (hP.2 (P.length - 1) (by omega)).2 (by omega)⟩

/-! ## Turn indices of lattice steps -/

omit [DecidableEq Label] in
theorem pos_eq_iff (w v : MW17.Pos) : w = v ↔ w 0 = v 0 ∧ w 1 = v 1 :=
  ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => pos_ext h.1 h.2⟩

omit [DecidableEq Label] in
theorem tau_coord (u w : MW17.Pos) : tauIndex u w =
    if w 0 = u 1 ∧ w 1 = -u 0 then 1 else if w 0 = -u 0 ∧ w 1 = -u 1 then 2
      else if w 0 = -u 1 ∧ w 1 = u 0 then 3 else 0 := by
  have e1 : w = rho u ↔ w 0 = u 1 ∧ w 1 = -u 0 := by rw [pos_eq_iff]; simp [rho]
  have e2 : w = rho (rho u) ↔ w 0 = -u 0 ∧ w 1 = -u 1 := by rw [pos_eq_iff]; simp [rho]
  have e3 : w = rho (rho (rho u)) ↔ w 0 = -u 1 ∧ w 1 = u 0 := by rw [pos_eq_iff]; simp [rho]
  unfold tauIndex
  by_cases c1 : w 0 = u 1 ∧ w 1 = -u 0
  · rw [if_pos (e1.2 c1), if_pos c1]
  rw [if_neg (mt e1.1 c1), if_neg c1]
  by_cases c2 : w 0 = -u 0 ∧ w 1 = -u 1
  · rw [if_pos (e2.2 c2), if_pos c2]
  rw [if_neg (mt e2.1 c2), if_neg c2]
  by_cases c3 : w 0 = -u 1 ∧ w 1 = u 0
  · rw [if_pos (e3.2 c3), if_pos c3]
  rw [if_neg (mt e3.1 c3), if_neg c3]

/-- `τ` positions of unit vectors, in coordinates. -/
def tauZ (x0 x1 y0 y1 : ℤ) : ℕ :=
  if y0 = x1 ∧ y1 = -x0 then 1 else if y0 = -x0 ∧ y1 = -x1 then 2
    else if y0 = -x1 ∧ y1 = x0 then 3 else 0

def UnitZ (x0 x1 : ℤ) : Prop :=
  (x0 = 1 ∧ x1 = 0) ∨ (x0 = -1 ∧ x1 = 0) ∨ (x0 = 0 ∧ x1 = 1) ∨ (x0 = 0 ∧ x1 = -1)

theorem tauZ_pos {x0 x1 y0 y1 : ℤ} (hx : UnitZ x0 x1) (hy : UnitZ y0 y1)
    (hne : ¬(x0 = y0 ∧ x1 = y1)) : 0 < tauZ x0 x1 y0 y1 := by
  revert hne
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem tauZ_ne {x0 x1 y0 y1 z0 z1 : ℤ} (hx : UnitZ x0 x1) (hy : UnitZ y0 y1)
    (hz : UnitZ z0 z1) (h1 : ¬(x0 = y0 ∧ x1 = y1)) (h2 : ¬(x0 = z0 ∧ x1 = z1))
    (h3 : ¬(y0 = z0 ∧ y1 = z1)) : tauZ x0 x1 y0 y1 ≠ tauZ x0 x1 z0 z1 := by
  revert h1 h2 h3
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem tau_eq_tauZ (u w : MW17.Pos) : tauIndex u w = tauZ (u 0) (u 1) (w 0) (w 1) := by
  rw [tau_coord]; rfl

theorem unit_of_nbr {c a : MW17.Pos} (ha : Curve.Nbr c a) : UnitZ ((a - c) 0) ((a - c) 1) := by
  rw [Curve.nbr_iff] at ha
  simp only [UnitZ, Pi.sub_apply]
  omega

theorem sub_ne {c a b : MW17.Pos} (h : a ≠ b) : ¬((a - c) 0 = (b - c) 0 ∧ (a - c) 1 = (b - c) 1) := by
  rw [Ne, pos_eq_iff] at h
  simp only [Pi.sub_apply]
  omega

theorem tau_pos {c a b : MW17.Pos} (ha : Curve.Nbr c a) (hb : Curve.Nbr c b) (hab : a ≠ b) :
    0 < tauIndex (a - c) (b - c) := by
  rw [tau_eq_tauZ]
  exact tauZ_pos (unit_of_nbr ha) (unit_of_nbr hb) (sub_ne hab)

theorem tau_ne {c a b b' : MW17.Pos} (ha : Curve.Nbr c a) (hb : Curve.Nbr c b)
    (hb' : Curve.Nbr c b') (h1 : a ≠ b) (h2 : a ≠ b') (h3 : b ≠ b') :
    tauIndex (a - c) (b - c) ≠ tauIndex (a - c) (b' - c) := by
  rw [tau_eq_tauZ, tau_eq_tauZ]
  exact tauZ_ne (unit_of_nbr ha) (unit_of_nbr hb) (unit_of_nbr hb') (sub_ne h1) (sub_ne h2)
    (sub_ne h3)

end MW17.SKey

end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.SStmt
import Lemmas.DLastContact
import Lemmas.Escape
import Lemmas.StopGeo
import Lemmas.CurveKit
import Lemmas.PlanarToolkit
import Lemmas.SKey
import Lemmas.SPrep
import Lemmas.SP
import Lemmas.DSplice
import Lemmas.ClaimU
-/
/- Source Lemmas.TEscape; source SHA256 fddb43e0576e7470af752b76f83aa5f4f006fa5a2c8d1200f1fd83263ac19479 -/
section
set_option autoImplicit false


/-!
# Lemma T: planar escape/contact wrapper

UNCOMPILED for Lean 4.30.0 / Mathlib
c5ea00351c28e24afc9f0f84379aa41082b1188f.

The type-1 cases use `StopGeo.stop_geo` and `Escape.polygon_escape`.
The type-2 case constructs the three-piece doubled-lattice walk and invokes
`Escape.escape`; no additional planar theorem is introduced.
-/

namespace MW17.LemmaTN

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry
open Tile.Geometry.Planar Tile.Geometry.Planar.ClosedWalk
open MW17 MW17.Profile MW17.LemmaS MW17.Curve MW17.Planar

variable {Label : Type*} [DecidableEq Label]

/-- The full reference word `P[0..k] D`. -/
def TRef {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) : List (PTile Label) :=
  P.take (R.k + 1) ++ R.D

private def Type1Closure {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) : Prop :=
  S.seed (ps R.D (R.D.length - 1)) ≠ none ∨
    ∃ z ∈ P.take (R.k + 1), z.1 = ps R.D (R.D.length - 1)

private def Type2Closure {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) : Prop :=
  2 ≤ R.D.length ∧
    mid2 R.D (R.D.length - 2) 0 = ell2 S m ∧
    ∀ j, HasGlue P j → mid2 P j 0 = ell2 S m →
      mid2 R.D (R.D.length - 2) 1 < mid2 P j 1

private def ContactConclusion {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P)
    (X : List (PTile Label)) : Prop :=
  ∃ e a : ℕ,
    a + 2 ≤ R.D.length ∧
    R.k + 1 ≤ e ∧ e + 1 < X.length ∧
    ps X e = ps (Epre R) (R.k + 1 + a) ∧
    (∀ y' i, e < y' → y' < X.length → i < (Epre R).length →
      ps X y' ≠ ps (Epre R) i) ∧
    (tauIndex
        (ps (TRef R) (R.k + 1 + a - 1) -
          ps (TRef R) (R.k + 1 + a))
        (ps (TRef R) (R.k + 1 + a + 1) -
          ps (TRef R) (R.k + 1 + a)) <
      tauIndex
        (ps (TRef R) (R.k + 1 + a - 1) -
          ps (TRef R) (R.k + 1 + a))
        (ps X (e + 1) - ps (TRef R) (R.k + 1 + a)) ↔
      Profile.sign R.s = 1)

/-! ## List and record accessors -/

omit [DecidableEq Label] in
private theorem tl_take_of_lt (W : List (PTile Label)) {n i : ℕ} (hi : i < n) :
    tl (W.take n) i = tl W i := by
  simp [tl, List.getD, List.getElem?_take_of_lt hi]

private theorem take_dropLast_eq_take_p2m_a92a0caa4467 {β : Type*} (l : List β) {n : ℕ}
    (h : n < l.length) : l.dropLast.take n = l.take n := by
  induction l generalizing n with
  | nil => simp at h
  | cons x xs ih =>
      cases n with
      | zero => simp
      | succ n =>
          cases xs with
          | nil => simp at h
          | cons y ys =>
              simp only [List.dropLast_cons_cons, List.take_succ_cons,
                List.cons.injEq, true_and]
              exact ih (by simpa using h)

omit [DecidableEq Label] in
private theorem tl_dropLast_of_lt (D : List (PTile Label)) {i : ℕ}
    (hi : i < D.length - 1) : tl D.dropLast i = tl D i := by
  have ht := take_dropLast_eq_take_p2m_a92a0caa4467 D (n := i + 1) (by omega)
  calc
    tl D.dropLast i = tl (D.dropLast.take (i + 1)) i :=
      (tl_take_of_lt D.dropLast (n := i + 1) (i := i) (by omega)).symm
    _ = tl (D.take (i + 1)) i := by rw [ht]
    _ = tl D i := tl_take_of_lt D (n := i + 1) (i := i) (by omega)

private theorem Epre_len {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) :
    (Epre R).length = R.k + 1 + (R.D.length - 1) := SPrep.rec_len R

private theorem rec_D2 {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) : 2 ≤ R.D.length := by
  have hv : R.k + 1 < (Epre R).length := (SPrep.rec_visE R).1
  have hl := Epre_len R
  rw [hl] at hv
  omega

private theorem TRef_length_p2m_a92a0caa4467 {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) :
    (TRef R).length = R.k + 1 + R.D.length := by
  have hk := SPrep.rec_kP R
  unfold TRef
  simp only [List.length_append, List.length_take]
  rw [Nat.min_eq_left (by omega)]

private theorem TRef_ps_le {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {i : ℕ} (hi : i ≤ R.k) :
    ps (TRef R) i = ps P i := by
  unfold TRef ps
  rw [ClaimU.tl_take_append_le P R.D (k := R.k) (j := i)
    (by have := SPrep.rec_kP R; omega) hi]

private theorem TRef_ps_D_p2m_a92a0caa4467 {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {a : ℕ}
    (ha : a < R.D.length) :
    ps (TRef R) (R.k + 1 + a) = ps R.D a := by
  unfold TRef ps
  rw [ClaimU.tl_take_append_gt P R.D
    (k := R.k) (j := R.k + 1 + a) (by have := SPrep.rec_kP R; omega) (by omega)]
  rw [show R.k + 1 + a - (R.k + 1) = a by omega]

private theorem Epre_ps_le {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {i : ℕ} (hi : i ≤ R.k) :
    ps (Epre R) i = ps P i := by
  simpa [Epre] using SPrep.rec_ps_le R hi

private theorem Epre_ps_D {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {a : ℕ}
    (ha : a < R.D.length - 1) :
    ps (Epre R) (R.k + 1 + a) = ps R.D a := by
  unfold Epre ps
  rw [ClaimU.tl_take_append_gt P R.D.dropLast
    (k := R.k) (j := R.k + 1 + a) (by have := SPrep.rec_kP R; omega) (by omega)]
  rw [show R.k + 1 + a - (R.k + 1) = a by omega,
    tl_dropLast_of_lt R.D ha]

private theorem TRef_Epre_ps {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {i : ℕ}
    (hi : i < (Epre R).length) : ps (TRef R) i = ps (Epre R) i := by
  by_cases hik : i ≤ R.k
  · rw [TRef_ps_le R hik, Epre_ps_le R hik]
  · obtain ⟨a, ha⟩ : ∃ a, i = R.k + 1 + a :=
      ⟨i - (R.k + 1), by omega⟩
    subst i
    have hlen := Epre_len R
    have ha' : a < R.D.length - 1 := by omega
    rw [TRef_ps_D_p2m_a92a0caa4467 R (by omega), Epre_ps_D R ha']

private theorem TRef_arc_adj {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {q : ℕ}
    (hq0 : R.k ≤ q) (hq1 : q < R.k + R.D.length) :
    Curve.Nbr (ps (TRef R) q) (ps (TRef R) (q + 1)) := by
  rcases R.encl with
    ⟨_hP, _hvis, _hk, _hne, hDpath, _hinv, _hnoback,
      _hgrows, _hD0, hjoin, _hvisE, _hclose⟩
  by_cases hqk : q = R.k
  · subst q
    rw [TRef_ps_le R le_rfl,
      show R.k + 1 = R.k + 1 + 0 by omega,
      TRef_ps_D_p2m_a92a0caa4467 R (by have := rec_D2 R; omega)]
    simpa [ps] using nbr_of_interacts hjoin
  · obtain ⟨a, ha⟩ : ∃ a, q = R.k + 1 + a :=
      ⟨q - (R.k + 1), by omega⟩
    subst q
    have haD : a + 1 < R.D.length := by omega
    rw [TRef_ps_D_p2m_a92a0caa4467 R (by omega),
      show R.k + 1 + a + 1 = R.k + 1 + (a + 1) by omega,
      TRef_ps_D_p2m_a92a0caa4467 R haD]
    exact nbr_of_isPath hDpath (i := a) haD

private theorem TRef_arc_inj_of_last_ne {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P)
    (hlast : ps R.D (R.D.length - 1) ≠ ps P R.k) :
    ∀ i, R.k ≤ i → i ≤ R.k + R.D.length →
      ∀ j, R.k ≤ j → j ≤ R.k + R.D.length →
        ps (TRef R) i = ps (TRef R) j → i = j := by
  intro i hik hiu j hjk hju hij
  have hD2 := rec_D2 R
  have hEpath := SPrep.rec_path R
  rcases R.encl with
    ⟨_hP, _hvis, _hk, _hne, hDpath, _hinv, _hnoback,
      _hgrows, _hD0, _hjoin, _hvisE, _hclose⟩
  by_cases hiLast : i = R.k + R.D.length
  · subst i
    by_cases hjLast : j = R.k + R.D.length
    · exact hjLast.symm
    · have hjlt : j < R.k + R.D.length := by omega
      by_cases hjk0 : j = R.k
      · subst j
        have hmap : ps (TRef R) (R.k + R.D.length) =
            ps R.D (R.D.length - 1) := by
          rw [show R.k + R.D.length =
              R.k + 1 + (R.D.length - 1) by omega,
            TRef_ps_D_p2m_a92a0caa4467 R (by omega)]
        rw [hmap, TRef_ps_le R le_rfl] at hij
        exact (hlast hij).elim
      · obtain ⟨a, ha⟩ : ∃ a, j = R.k + 1 + a :=
          ⟨j - (R.k + 1), by omega⟩
        subst j
        have haD : a < R.D.length - 1 := by omega
        have hpos : ps R.D (R.D.length - 1) = ps R.D a := by
          simpa only [show R.k + R.D.length =
              R.k + 1 + (R.D.length - 1) by omega,
            TRef_ps_D_p2m_a92a0caa4467 R (show R.D.length - 1 < R.D.length by omega),
            TRef_ps_D_p2m_a92a0caa4467 R (show a < R.D.length by omega)] using hij
        have := hDpath.2 (R.D.length - 1) a (by omega) (by omega) hpos
        omega
  · by_cases hjLast : j = R.k + R.D.length
    · subst j
      exact (TRef_arc_inj_of_last_ne R hlast
        (R.k + R.D.length) (by omega) le_rfl i hik hiu hij.symm).symm
    · have hiE : i < (Epre R).length := by
        rw [Epre_len R]
        omega
      have hjE : j < (Epre R).length := by
        rw [Epre_len R]
        omega
      apply hEpath.2 i j hiE hjE
      exact (TRef_Epre_ps R hiE).symm.trans (hij.trans (TRef_Epre_ps R hjE))

/-! ## The common positional last contact -/

private theorem record_last_contact {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {X : List (PTile Label)}
    (hX : HSuccessful S m X)
    (hpre : ∀ i, i ≤ R.k → tl X i = tl P i)
    (hsucc : ps X (R.k + 1) = ps R.D 0)
    (hvis : Visible X R.k) :
    ∃ e a : ℕ,
      a + 2 ≤ R.D.length ∧
      R.k + 1 ≤ e ∧ e + 1 < X.length ∧
      ps X e = ps (Epre R) (R.k + 1 + a) ∧
      ∀ y' i, e < y' → y' < X.length → i < (Epre R).length →
        ps X y' ≠ ps (Epre R) i := by
  classical
  have hD2 := rec_D2 R
  have hkE : R.k + 1 < (Epre R).length := (SPrep.rec_visE R).1
  have hinit : ps X (R.k + 1) = ps (Epre R) (R.k + 1) := by
    calc
      ps X (R.k + 1) = ps R.D 0 := hsucc
      _ = ps (Epre R) (R.k + 1) :=
        (Epre_ps_D R (a := 0) (by omega)).symm
  obtain ⟨e, b, hke, heX, hb, hcontact, hafter⟩ :=
    DLastContact.last_contact_exists
      (Epre R) X ((Epre R).length - 1) (R.k + 1) (R.k + 1)
      hvis.1 (by omega) hinit
  have hbE : b < (Epre R).length := by omega
  have hbk : R.k + 1 ≤ b := by
    by_contra h
    have hble : b ≤ R.k := by omega
    have hXb : ps X b = ps P b := by
      simpa [ps] using congrArg Prod.fst (hpre b hble)
    have hEb : ps (Epre R) b = ps P b := Epre_ps_le R hble
    have hsame : ps X e = ps X b := hcontact.trans (hEb.trans hXb.symm)
    have := hX.1.1.2 e b heX (by have := hvis.1; omega) hsame
    omega
  have he1 : e + 1 < X.length := by
    by_contra h
    have helast : e + 1 = X.length := by omega
    have heh : ps X e 1 = hHeight m := (hX.2 e heX).2 helast
    have hlow := R.low (tl (Epre R) b) (SP.tl_mem hbE)
    change ps (Epre R) b 1 ≠ hHeight m at hlow
    apply hlow
    rw [← hcontact]
    exact heh
  have haD : b - (R.k + 1) + 2 ≤ R.D.length := by
    have hlen := Epre_len R
    omega
  refine ⟨e, b - (R.k + 1), haD, hke, he1, ?_, ?_⟩
  · simpa [show R.k + 1 + (b - (R.k + 1)) = b by omega] using hcontact
  · intro y i hey hy hi
    exact hafter y i hey hy (by omega)

/-! ## Type-1 return graph -/

private def t1V (S : System 2 Label) (P : List (PTile Label)) (k : ℕ) :
    Set MW17.Pos :=
  {x | S.seed x ≠ none ∨ ∃ a, a ≤ k ∧ ps P a = x}

private def t1Rel (S : System 2 Label) (P : List (PTile Label)) (k : ℕ) :
    MW17.Pos → MW17.Pos → Prop :=
  fun x y =>
    Curve.Nbr x y ∧
    x ∈ t1V S P k ∧ y ∈ t1V S P k ∧
    (x 0 + y 0 = mid2 P k 0 → mid2 P k 1 < x 1 + y 1)



private theorem rtg_segment {β : Type*} {Rr : β → β → Prop} (f : ℕ → β)
    {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ i, a ≤ i → i < b → Rr (f i) (f (i + 1))) :
    Relation.ReflTransGen Rr (f a) (f b) := by
  induction b generalizing a with
  | zero =>
      have : a = 0 := by omega
      subst a
      exact Relation.ReflTransGen.refl
  | succ b ih =>
      by_cases h : a = b + 1
      · subst a
        exact Relation.ReflTransGen.refl
      · have hab' : a ≤ b := by omega
        exact (ih (a := a) hab'
          (fun i hai hib => hstep i hai (by omega))).tail
          (hstep b hab' (by omega))

private theorem rec_clear_cut {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) :
    SeedClearOf S (mid2 P R.k 0) := by
  obtain ⟨s, k, D, vis, encl, low, same, turn, cut, full, clear⟩ := R
  cases s with
  | plus =>
      apply clear
      exact ⟨le_of_lt cut.2, le_rfl⟩
  | minus =>
      apply clear
      exact ⟨le_rfl, le_of_lt cut.2⟩

private theorem seed_nbr_off_line {S : System 2 Label} {X : ℤ}
    (hodd : X % 2 = 1) (hclear : SeedClearOf S X)
    {q r : MW17.Pos} (hq : S.seed q ≠ none) (hn : Curve.Nbr q r) :
    q 0 + r 0 ≠ X := by
  intro hline
  have hc := hclear q hq
  rw [Curve.nbr_iff] at hn
  rcases hn with h | h | h | h <;> omega

private theorem index_of_mem_take {P : List (PTile Label)} {n : ℕ}
    {z : PTile Label} (hz : z ∈ P.take n) :
    ∃ a, a < n ∧ a < P.length ∧ z = tl P a := by
  rw [List.mem_iff_getElem] at hz
  rcases hz with ⟨a, ha, rfl⟩
  have haN : a < n := by
    have : (P.take n).length = min n P.length := List.length_take
    omega
  have haP : a < P.length := by
    have : (P.take n).length = min n P.length := List.length_take
    omega
  refine ⟨a, haN, haP, ?_⟩
  simp [tl, ha, haP]

/-! ## Ordinary type-1 closure: `stop_geo` -/

private theorem type1_stop_contact {S : System 2 Label} {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    {P : List (PTile Label)} (R : Record S m P) {X : List (PTile Label)}
    (hX : HSuccessful S m X)
    (hpre : ∀ i, i ≤ R.k → tl X i = tl P i)
    (hsucc : ps X (R.k + 1) = ps R.D 0)
    (hvis : Visible X R.k)
    (h1 : Type1Closure R)
    (hlast : ps R.D (R.D.length - 1) ≠ ps P R.k) :
    ContactConclusion R X := by
  classical
  have hD2 := rec_D2 R
  rcases R.encl with
    ⟨hP, _hinc, hkP, hDne, hDpath, _hinv, _hnoback,
      hEgrows0, hD0, hjoin, _hvisE0, _hclose0⟩
  have hEgrows : GrowsFrom S S.seedState (Epre R) := by
    simpa [Epre] using hEgrows0
  have hEpath : IsPath S (Epre R) := hEgrows.1
  have hPpath : IsPath S P := hP.1.1
  have hXpath : IsPath S X := hX.1.1
  have hElow := SPrep.grows_low hbelow hEgrows R.low
  have hPtop := SPrep.hsucc_top hbelow hP
  have hPlast := (SKey.hsucc_last hP).2

  have hcutGlue : VisibleGlueOn P (mid2 P R.k 0) R.k :=
    ClaimU.visibleGlueOn_of_visible R.cut.1.1
  have hoddCut := SPrep.rec_k_odd R
  have hclearCut := rec_clear_cut R

  have hRelP : ∀ a, a < R.k →
      t1Rel S P R.k (ps P a) (ps P (a + 1)) := by
    intro a ha
    have haP : a + 1 < P.length := by omega
    refine ⟨nbr_of_isPath hPpath (i := a) haP,
      Or.inr ⟨a, by omega, rfl⟩,
      Or.inr ⟨a + 1, by omega, rfl⟩, ?_⟩
    intro hline
    change mid2 P a 0 = mid2 P R.k 0 at hline
    change mid2 P R.k 1 < mid2 P a 1
    exact SPrep.lowest_lt hPpath hcutGlue haP hline (by omega)

  have hSeedEdge :
      Tile.Geometry.RestrictedEdge Tile.Geometry.Adjacent S.seed.support ≤
        t1Rel S P R.k := by
    intro x y hxy
    rcases hxy with ⟨hx, hy, hadj⟩
    change S.seed x ≠ none at hx
    change S.seed y ≠ none at hy
    have hn := Tile.Geometry.Planar.unitStep_ofPosition_iff.mpr hadj
    refine ⟨hn, Or.inl hx, Or.inl hy, ?_⟩
    intro hline
    exact (seed_nbr_off_line hoddCut hclearCut hx hn hline).elim

  obtain ⟨qP, tP, hqP, hintP⟩ := hP.1.2.2.2.1
  change S.seed qP = some tP at hqP
  have hqPne : S.seed qP ≠ none := by rw [hqP]; simp
  have hAttachP : t1Rel S P R.k qP (ps P 0) := by
    have hn : Curve.Nbr qP (ps P 0) := by
      simpa [ps] using nbr_of_interacts hintP
    refine ⟨hn, Or.inl hqPne, Or.inr ⟨0, Nat.zero_le _, rfl⟩, ?_⟩
    intro hline
    exact (seed_nbr_off_line hoddCut hclearCut hqPne hn hline).elim

  have hPchain0 : Relation.ReflTransGen (t1Rel S P R.k)
      (ps P 0) (ps P R.k) :=
    rtg_segment (Rr := t1Rel S P R.k) (fun i => ps P i)
      (a := 0) (b := R.k) (Nat.zero_le _) (by
        intro i _ hi
        exact hRelP i hi)

  have hconn : Relation.ReflTransGen (t1Rel S P R.k)
      (ps (TRef R) (R.k + R.D.length)) (ps (TRef R) R.k) := by
    have hlastMap : ps (TRef R) (R.k + R.D.length) =
        ps R.D (R.D.length - 1) := by
      rw [show R.k + R.D.length = R.k + 1 + (R.D.length - 1) by omega,
        TRef_ps_D_p2m_a92a0caa4467 R (by omega)]
    rw [hlastMap, TRef_ps_le R le_rfl]
    rcases h1 with hseed | hprefix
    · have hSeedRaw : Relation.ReflTransGen
          (Tile.Geometry.RestrictedEdge Tile.Geometry.Adjacent S.seed.support)
          (ps R.D (R.D.length - 1)) qP :=
        S.seed_isAssembly.2 hseed hqPne
      have hSeedConn : Relation.ReflTransGen (t1Rel S P R.k)
          (ps R.D (R.D.length - 1)) qP :=
        Relation.ReflTransGen.mono hSeedEdge hSeedRaw
      exact ((hSeedConn.trans
        (Relation.ReflTransGen.single hAttachP)).trans hPchain0)
    · rcases hprefix with ⟨z, hz, hzpos⟩
      obtain ⟨a, haK1, haP, hza⟩ := index_of_mem_take hz
      have haK : a ≤ R.k := by omega
      have hstart : ps R.D (R.D.length - 1) = ps P a := by
        rw [← hzpos, hza]
        rfl
      rw [hstart]
      exact rtg_segment (Rr := t1Rel S P R.k) (fun i => ps P i)
        (a := a) (b := R.k) haK (by
          intro i _ hi
          exact hRelP i hi)

  have hEV : ∀ j, R.k < j → j < R.k + R.D.length →
      ps (TRef R) j ∉ t1V S P R.k := by
    intro j hkj hju hV
    have hjE : j < (Epre R).length := by
      rw [Epre_len R]
      omega
    have hmap := TRef_Epre_ps R hjE
    change S.seed (ps (TRef R) j) ≠ none ∨
      ∃ a, a ≤ R.k ∧ ps P a = ps (TRef R) j at hV
    rcases hV with hseed | hpref
    · have hvac := hEgrows.2.2.1 (tl (Epre R) j) (SP.tl_mem hjE)
      have hnone : S.seed (ps (Epre R) j) = none := by simpa [ps] using hvac
      rw [hmap] at hseed
      exact (hseed hnone).elim
    · rcases hpref with ⟨a, ha, hpos⟩
      have haE : a < (Epre R).length := by omega
      have haMap := Epre_ps_le R ha
      have heq : ps (Epre R) a = ps (Epre R) j := by
        rw [haMap, ← hmap]
        exact hpos
      have := hEpath.2 a j haE hjE heq
      omega

  have hlowE : ∀ j, R.k ≤ j → j ≤ R.k + R.D.length →
      ps (TRef R) j 1 ≤ hHeight m - 1 := by
    intro j _ hju
    by_cases hlastj : j = R.k + R.D.length
    · subst j
      have hlastMap : ps (TRef R) (R.k + R.D.length) =
          ps R.D (R.D.length - 1) := by
        rw [show R.k + R.D.length = R.k + 1 + (R.D.length - 1) by omega,
          TRef_ps_D_p2m_a92a0caa4467 R (by omega)]
      rw [hlastMap]
      rcases h1 with hseed | hprefix
      · have := hbelow _ hseed
        omega
      · rcases hprefix with ⟨z, hz, hzpos⟩
        obtain ⟨a, haK1, haP, hza⟩ := index_of_mem_take hz
        have htop := hPtop a (by omega)
        rw [hPlast] at htop
        have hpos : ps R.D (R.D.length - 1) = ps P a := by
          rw [← hzpos, hza]
          rfl
        rw [hpos]
        omega
    · have hjE : j < (Epre R).length := by
        rw [Epre_len R]
        omega
      have hh := hElow j hjE
      rw [TRef_Epre_ps R hjE]
      omega

  have hlowV : ∀ x ∈ t1V S P R.k, x 1 ≤ hHeight m - 1 := by
    intro x hx
    change S.seed x ≠ none ∨ ∃ a, a ≤ R.k ∧ ps P a = x at hx
    rcases hx with hx | ⟨a, ha, rfl⟩
    · have := hbelow x hx
      omega
    · have htop := hPtop a (by omega)
      rw [hPlast] at htop
      omega

  have hrayE : ∀ j, R.k ≤ j → j < R.k + R.D.length →
      ps (TRef R) j 0 + ps (TRef R) (j + 1) 0 =
        ps (TRef R) R.k 0 + ps (TRef R) (R.k + 1) 0 →
      ps (TRef R) R.k 1 + ps (TRef R) (R.k + 1) 1 ≤
        ps (TRef R) j 1 + ps (TRef R) (j + 1) 1 := by
    intro j _ hju hline
    by_cases hjk : j = R.k
    · subst j
      exact le_rfl
    · have hjGlue : HasGlue (TRef R) j := by
        unfold HasGlue
        rw [TRef_length_p2m_a92a0caa4467 R]
        omega
      have hnot := R.full.2.2 j hjGlue hjk
      by_contra hlt
      apply hnot
      exact ⟨hline, (not_le.mp hlt).le⟩

  have hRn : ∀ x y, t1Rel S P R.k x y → Curve.Nbr x y :=
    fun _ _ h => h.1
  have hRV : ∀ x y, t1Rel S P R.k x y →
      x ∈ t1V S P R.k ∧ y ∈ t1V S P R.k :=
    fun _ _ h => ⟨h.2.1, h.2.2.1⟩
  have hrayR : ∀ x y, t1Rel S P R.k x y →
      x 0 + y 0 = ps (TRef R) R.k 0 + ps (TRef R) (R.k + 1) 0 →
      ps (TRef R) R.k 1 + ps (TRef R) (R.k + 1) 1 < x 1 + y 1 := by
    intro x y hxy hline
    have hk0 := TRef_ps_le R (i := R.k) le_rfl
    have hk1 : ps (TRef R) (R.k + 1) = ps P (R.k + 1) := by
      rw [show R.k + 1 = R.k + 1 + 0 by omega,
        TRef_ps_D_p2m_a92a0caa4467 R (by omega), SPrep.rec_D0 R]
    have hr := hxy.2.2.2
    have h0 : x 0 + y 0 = ps P R.k 0 + ps P (R.k + 1) 0 := by
      rw [← hk0, ← hk1]
      exact hline
    have h := hr h0
    rw [hk0, hk1]
    exact h

  have hcoords := SPrep.outputDir_coords R.cut.1.2
  have hk0 := TRef_ps_le R (i := R.k) le_rfl
  have hk1 : ps (TRef R) (R.k + 1) = ps P (R.k + 1) := by
    rw [show R.k + 1 = R.k + 1 + 0 by omega,
      TRef_ps_D_p2m_a92a0caa4467 R (by omega), SPrep.rec_D0 R]
  have hdir : ps (TRef R) (R.k + 1) 0 =
      ps (TRef R) R.k 0 + Profile.sign R.s := by
    rw [hk0, hk1]
    exact hcoords.1
  have hhor : ps (TRef R) (R.k + 1) 1 = ps (TRef R) R.k 1 := by
    rw [hk0, hk1]
    exact hcoords.2
  have hsign : Profile.sign R.s = 1 ∨ Profile.sign R.s = -1 := by
    cases R.s <;> simp [Profile.sign]

  have hfe : ps X R.k = ps (TRef R) R.k := by
    rw [TRef_ps_le R le_rfl]
    simpa [ps] using congrArg Prod.fst (hpre R.k le_rfl)
  have hfe1 : ps X (R.k + 1) = ps (TRef R) (R.k + 1) := by
    rw [show R.k + 1 = R.k + 1 + 0 by omega,
      TRef_ps_D_p2m_a92a0caa4467 R (by omega)]
    exact hsucc
  have hvg : R.k + 1 < X.length := hvis.1
  have hpn : R.k + 1 ≤ X.length - 1 := by omega
  have hstep : ∀ j < X.length - 1,
      Curve.Nbr (ps X j) (ps X (j + 1)) := by
    intro j hj
    exact nbr_of_isPath hXpath (i := j) (by omega)
  have hfinj : ∀ i ≤ X.length - 1, ∀ j ≤ X.length - 1,
      ps X i = ps X j → i = j := by
    intro i hi j hj hij
    exact hXpath.2 i j (by omega) (by omega) hij
  have hhigh : hHeight m ≤ ps X (X.length - 1) 1 := by
    rw [(SKey.hsucc_last hX).2]

  obtain ⟨e, he0, heN, hafterArc, hcase⟩ :=
    StopGeo.stop_geo
      (fun i => ps (TRef R) i)
      (p := R.k) (u := R.k + R.D.length) (by omega)
      (fun j hj0 hj1 => TRef_arc_adj R hj0 hj1)
      (TRef_arc_inj_of_last_ne R hlast)
      (t1V S P R.k) (t1Rel S P R.k)
      hRn hRV hconn hEV
      (hHeight m) hlowE hlowV
      (σ := Profile.sign R.s) hsign hdir hhor hrayE hrayR
      (fun i => ps X i) (X.length - 1) hpn hfe hfe1 hstep hfinj hhigh

  rcases hcase with heV | ⟨r, hkr, hru, her, hturn⟩
  · have heX : e < X.length := by omega
    change S.seed (ps X e) ≠ none ∨
      ∃ a, a ≤ R.k ∧ ps P a = ps X e at heV
    rcases heV with hseed | ⟨a, ha, hpos⟩
    · have hvac := hX.1.2.2.1 (tl X e) (SP.tl_mem heX)
      have hnone : S.seed (ps X e) = none := by simpa [ps] using hvac
      exact (hseed hnone).elim
    · have hXa : ps X a = ps P a := by
        simpa [ps] using congrArg Prod.fst (hpre a ha)
      have := hXpath.2 a e (by omega) heX (hXa.trans hpos)
      omega
  · have hrE : r < (Epre R).length := by
      rw [Epre_len R]
      omega
    have hcontact : ps X e = ps (Epre R) r := by
      rw [← TRef_Epre_ps R hrE]
      exact her
    have he1 : e + 1 < X.length := by omega
    refine ⟨e, r - (R.k + 1), ?_, he0, he1, ?_, ?_, ?_⟩
    · omega
    · simpa [show R.k + 1 + (r - (R.k + 1)) = r by omega] using hcontact
    · intro y i hey hy hi
      by_cases hik : R.k ≤ i
      · have hi' := hi
        rw [Epre_len R] at hi'
        rw [← TRef_Epre_ps R hi]
        exact hafterArc y hey (by omega) i hik (by omega)
      · have hXi : ps X i = ps P i := by
          simpa [ps] using congrArg Prod.fst (hpre i (by omega))
        have hEi : ps (Epre R) i = ps P i := Epre_ps_le R (by omega)
        intro hEq
        have := hXpath.2 i y (by omega) hy (hXi.trans (hEi.symm.trans hEq.symm))
        omega
    · simpa [show R.k + 1 + (r - (R.k + 1)) = r by omega] using hturn

/-! ## Direct type-1 cycle: `polygon_escape` -/

private theorem type1_direct_contact {S : System 2 Label} {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    {P : List (PTile Label)} (R : Record S m P) {X : List (PTile Label)}
    (hX : HSuccessful S m X)
    (hpre : ∀ i, i ≤ R.k → tl X i = tl P i)
    (hsucc : ps X (R.k + 1) = ps R.D 0)
    (hvis : Visible X R.k)
    (hdirect : ps R.D (R.D.length - 1) = ps P R.k) :
    ContactConclusion R X := by
  classical
  have hD2 := rec_D2 R
  obtain ⟨e, a, ha, he0, he1, hcontact, hafter⟩ :=
    record_last_contact R hX hpre hsucc hvis
  obtain ⟨c, hc⟩ : ∃ c : ℕ → MW17.Pos,
      c = fun q => ps (TRef R) (R.k + q) := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N, N = R.D.length := ⟨_, rfl⟩
  have hcyc : c N = c 0 := by
    rw [hc, hNdef]
    show ps (TRef R) (R.k + R.D.length) = ps (TRef R) (R.k + 0)
    rw [Nat.add_zero,
      show R.k + R.D.length = R.k + 1 + (R.D.length - 1) by omega,
      TRef_ps_D_p2m_a92a0caa4467 R (by omega), TRef_ps_le R le_rfl]
    exact hdirect
  have hadj : ∀ q < N, Curve.Nbr (c q) (c (q + 1)) := by
    intro q hq
    rw [hNdef] at hq
    rw [hc]
    exact TRef_arc_adj R (q := R.k + q) (by omega) (by omega)
  have hinj : ∀ i < N, ∀ j < N, c i = c j → i = j := by
    intro i hi j hj hij
    have hiE : R.k + i < (Epre R).length := by
      rw [Epre_len R]
      rw [hNdef] at hi
      omega
    have hjE : R.k + j < (Epre R).length := by
      rw [Epre_len R]
      rw [hNdef] at hj
      omega
    have hEpath := SPrep.rec_path R
    have := hEpath.2 (R.k + i) (R.k + j) hiE hjE (by
      have hij' : ps (TRef R) (R.k + i) = ps (TRef R) (R.k + j) := by
        simpa [hc] using hij
      exact (TRef_Epre_ps R hiE).symm.trans (hij'.trans (TRef_Epre_ps R hjE)))
    omega
  have hN3 : 3 ≤ N := by
    have hN2 : 2 ≤ N := by simpa [hNdef] using hD2
    by_contra h
    have h23 : N = 2 ∨ N = 3 := by omega
    rcases h23 with h2 | h3
    · subst h2
      rcases R.encl with
        ⟨_hp, _hi, _hk, _hd, _hdp, _hinv, hnoback,
          _hg, _hD0, _hj, _hv, _hc⟩
      have hnb := hnoback R.k (by
        show R.k + 2 < (TRef R).length
        rw [TRef_length_p2m_a92a0caa4467 R, ← hNdef]
        omega)
      have hcyc' : ps (TRef R) (R.k + 2) = ps (TRef R) R.k := by
        simpa [hc] using hcyc
      apply hnb
      exact hcyc'
    · subst h3
      have h0 : Curve.Nbr (c 0) (c 1) := hadj 0 (by omega)
      have h1 : Curve.Nbr (c 1) (c 2) := hadj 1 (by omega)
      have h2 : Curve.Nbr (c 2) (c 3) := hadj 2 (by omega)
      rw [hcyc] at h2
      rw [Curve.nbr_iff] at h0 h1 h2
      rcases h0 with h0 | h0 | h0 | h0 <;>
        rcases h1 with h1 | h1 | h1 | h1 <;>
        rcases h2 with h2 | h2 | h2 | h2 <;> omega
  have hElow := SPrep.grows_low hbelow (SPrep.rec_grows R) R.low
  have hlow : ∀ q < N, c q 1 ≤ hHeight m - 1 := by
    intro q hq
    have hqE : R.k + q < (Epre R).length := by
      rw [Epre_len R]
      rw [hNdef] at hq
      omega
    have hh : ps (Epre R) (R.k + q) 1 < hHeight m := hElow (R.k + q) hqE
    have hcq : c q = ps (TRef R) (R.k + q) := by rw [hc]
    rw [hcq, TRef_Epre_ps R hqE]
    omega
  have hsign : Profile.sign R.s = 1 ∨ Profile.sign R.s = -1 := by
    cases R.s <;> simp [Profile.sign]
  have hcoords := SPrep.outputDir_coords R.cut.1.2
  have hc0 : c 0 = ps P R.k := by
    rw [hc]
    show ps (TRef R) (R.k + 0) = ps P R.k
    rw [Nat.add_zero, TRef_ps_le R le_rfl]
  have hc1 : c 1 = ps P (R.k + 1) := by
    rw [hc]
    show ps (TRef R) (R.k + 1) = ps P (R.k + 1)
    rw [show R.k + 1 = R.k + 1 + 0 by omega,
      TRef_ps_D_p2m_a92a0caa4467 R (by omega), SPrep.rec_D0 R]
  have hdir : c 1 0 = c 0 0 + Profile.sign R.s := by
    rw [hc0, hc1]
    exact hcoords.1
  have hhor : c 1 1 = c 0 1 := by
    rw [hc0, hc1]
    exact hcoords.2
  have hray : ∀ q < N,
      c q 0 + c (q + 1) 0 = c 0 0 + c 1 0 →
      c 0 1 + c 1 1 ≤ c q 1 + c (q + 1) 1 := by
    intro q hq hline
    have hg : HasGlue (TRef R) (R.k + q) := by
      unfold HasGlue
      rw [TRef_length_p2m_a92a0caa4467 R]
      rw [hNdef] at hq
      omega
    by_cases hq0 : q = 0
    · subst q
      exact le_rfl
    · have hne : R.k + q ≠ R.k := by omega
      have hnot := R.full.2.2 (R.k + q) hg hne
      by_contra hlt
      apply hnot
      simpa [hc, Nat.add_zero] using And.intro hline (show
        c q 1 + c (q + 1) 1 ≤ c 0 1 + c 1 1 by omega)

  obtain ⟨f, hf⟩ : ∃ f : ℕ → MW17.Pos,
      f = fun t => ps X (e + t) := ⟨_, rfl⟩
  obtain ⟨n, hndef⟩ : ∃ n, n = X.length - 1 - e := ⟨_, rfl⟩
  have hf0 : f 0 = c (a + 1) := by
    rw [hf, hc]
    show ps X (e + 0) = ps (TRef R) (R.k + (a + 1))
    rw [Nat.add_zero, show R.k + (a + 1) = R.k + 1 + a by omega]
    exact hcontact.trans (TRef_Epre_ps R (by rw [Epre_len R]; omega)).symm
  have hstep : ∀ j < n, Curve.Nbr (f j) (f (j + 1)) := by
    intro j hj
    rw [hf]
    show Curve.Nbr (ps X (e + j)) (ps X (e + (j + 1)))
    exact nbr_of_isPath hX.1.1 (i := e + j) (by rw [hndef] at hj; omega)
  have hoff : ∀ j, 1 ≤ j → j ≤ n → ∀ i < N, f j ≠ c i := by
    intro j hj1 hjn i hi hEq
    have hEq' : ps X (e + j) = ps (TRef R) (R.k + i) := by
      rw [hf, hc] at hEq
      exact hEq
    have hiE : R.k + i < (Epre R).length := by
      rw [Epre_len R]
      rw [hNdef] at hi
      omega
    apply hafter (e + j) (R.k + i) (by omega)
      (by rw [hndef] at hjn; omega) hiE
    rw [← TRef_Epre_ps R hiE]
    exact hEq'
  have hhigh : hHeight m ≤ f n 1 := by
    rw [hf, hndef]
    show hHeight m ≤ ps X (e + (X.length - 1 - e)) 1
    rw [show e + (X.length - 1 - e) = X.length - 1 by omega,
      (SKey.hsucc_last hX).2]
  have hEsc := Escape.polygon_escape c N hN3 hcyc hadj hinj
    (hHeight m) hlow (i0 := 0) (by omega) hsign hdir hhor hray
    (r := a + 1) (by omega) (by rw [hNdef]; omega)
    f n hf0 hstep hoff hhigh
  refine ⟨e, a, ha, he0, he1, hcontact, hafter, ?_⟩
  have e1 : c (a + 1 - 1) = ps (TRef R) (R.k + 1 + a - 1) := by
    rw [hc]
    show ps (TRef R) (R.k + (a + 1 - 1)) = ps (TRef R) (R.k + 1 + a - 1)
    congr 1
    omega
  have e2 : c (a + 1) = ps (TRef R) (R.k + 1 + a) := by
    rw [hc]
    show ps (TRef R) (R.k + (a + 1)) = ps (TRef R) (R.k + 1 + a)
    congr 1
    omega
  have e3 : c (a + 1 + 1) = ps (TRef R) (R.k + 1 + a + 1) := by
    rw [hc]
    show ps (TRef R) (R.k + (a + 1 + 1)) = ps (TRef R) (R.k + 1 + a + 1)
    congr 1
    omega
  have e4 : f 1 = ps X (e + 1) := by rw [hf]
  rw [e1, e2, e3, e4] at hEsc
  exact hEsc

/-! ## Type-2 helpers -/

omit [DecidableEq Label] in
private theorem tl_mem_take_of_lt (P : List (PTile Label)) {n i : ℕ}
    (hi : i < n) (hn : n ≤ P.length) : tl P i ∈ P.take n := by
  have hlen : (P.take n).length = n := by simp [Nat.min_eq_left hn]
  have hm : tl (P.take n) i ∈ P.take n := SP.tl_mem (by rw [hlen]; exact hi)
  rw [tl_take_of_lt P hi] at hm
  exact hm

private theorem type2_last_ne_prefix {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P)
    (hnot1 : ¬ Type1Closure R) {j : ℕ} (hj : j ≤ R.k) :
    ps R.D (R.D.length - 1) ≠ ps P j := by
  intro heq
  apply hnot1
  right
  have hkP := SPrep.rec_kP R
  refine ⟨tl P j,
    tl_mem_take_of_lt P (n := R.k + 1) (i := j) (by omega) (by omega), ?_⟩
  change ps P j = ps R.D (R.D.length - 1)
  exact heq.symm

private theorem TRef_ps_last {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) :
    ps (TRef R) (R.k + R.D.length) = ps R.D (R.D.length - 1) := by
  have := rec_D2 R
  rw [show R.k + R.D.length = R.k + 1 + (R.D.length - 1) by omega,
    TRef_ps_D_p2m_a92a0caa4467 R (by omega)]

private theorem TRef_mid2_k {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) :
    mid2 (TRef R) R.k = mid2 P R.k := by
  unfold mid2
  rw [TRef_ps_le R le_rfl,
    show R.k + 1 = R.k + 1 + 0 by omega,
    TRef_ps_D_p2m_a92a0caa4467 R (by have := rec_D2 R; omega), SPrep.rec_D0 R]

private theorem TRef_last_mid2 {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) (hD2 : 2 ≤ R.D.length) :
    mid2 (TRef R) (R.k + R.D.length - 1) =
      mid2 R.D (R.D.length - 2) := by
  unfold mid2
  rw [show R.k + R.D.length - 1 = R.k + 1 + (R.D.length - 2) by omega,
    TRef_ps_D_p2m_a92a0caa4467 R (by omega),
    show R.k + 1 + (R.D.length - 2) + 1 = R.k + 1 + (R.D.length - 1) by omega,
    TRef_ps_D_p2m_a92a0caa4467 R (by omega),
    show R.D.length - 2 + 1 = R.D.length - 1 by omega]

private theorem mid2_TRef_Epre {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {i : ℕ}
    (hi : i + 1 < (Epre R).length) :
    mid2 (TRef R) i = mid2 (Epre R) i := by
  unfold mid2
  rw [TRef_Epre_ps R (by omega), TRef_Epre_ps R hi]

private theorem mid2_Epre_P {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {i : ℕ}
    (hi : i + 1 ≤ R.k) : mid2 (Epre R) i = mid2 P i := by
  unfold mid2
  rw [Epre_ps_le R (by omega), Epre_ps_le R hi]

private theorem TRef_prefix_eq_only {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P)
    (hnot1 : ¬ Type1Closure R) {i j : ℕ}
    (hik : R.k ≤ i) (hiu : i ≤ R.k + R.D.length) (hjk : j ≤ R.k)
    (h : ps (TRef R) i = ps (TRef R) j) : i = R.k ∧ j = R.k := by
  have hPpath := (SPrep.rec_hsucc R).1.1
  by_cases hik' : i ≤ R.k
  · have hi : i = R.k := by omega
    have hiP : i < P.length := by have := SPrep.rec_kP R; omega
    have hjP : j < P.length := by have := SPrep.rec_kP R; omega
    have hidx := hPpath.2 i j hiP hjP (by
      rw [← TRef_ps_le R hik', ← TRef_ps_le R hjk]
      exact h)
    exact ⟨hi, by omega⟩
  · by_cases hilast : i = R.k + R.D.length
    · subst i
      have hne := type2_last_ne_prefix R hnot1 hjk
      apply (hne (by
        calc
          ps R.D (R.D.length - 1) = ps (TRef R) (R.k + R.D.length) :=
            (TRef_ps_last R).symm
          _ = ps (TRef R) j := h
          _ = ps P j := TRef_ps_le R hjk)).elim
    · have hiE : i < (Epre R).length := by
        rw [Epre_len R]
        omega
      have hjE : j < (Epre R).length := by
        rw [Epre_len R]
        omega
      have hEpath := SPrep.rec_path R
      have hidx := hEpath.2 i j hiE hjE
        ((TRef_Epre_ps R hiE).symm.trans (h.trans (TRef_Epre_ps R hjE)))
      omega

private theorem dpt_P_TRef_of_lt {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {q : ℕ} (hq : q < 2 * R.k) :
    dpt (fun i => ps P i) q = dpt (fun i => ps (TRef R) i) q := by
  unfold dpt
  beta_reduce
  rw [TRef_ps_le R (i := q / 2) (by omega), TRef_ps_le R (i := (q + 1) / 2) (by omega)]

private theorem type2_A_inj {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P)
    (hnot1 : ¬ Type1Closure R) :
    (arc (fun i => ps (TRef R) i) (2 * R.k) (2 * R.D.length)).Inj := by
  have hlast : ps R.D (R.D.length - 1) ≠ ps P R.k :=
    type2_last_ne_prefix R hnot1 le_rfl
  apply arc_inj
  · intro q hq0 hq1
    exact TRef_arc_adj R (q := q / 2) (by omega) (by omega)
  · intro i i' hi0 hi1 hj0 hj1 heq
    exact TRef_arc_inj_of_last_ne R hlast i (by omega) (by omega)
      i' (by omega) (by omega) heq

private theorem type2_C_inj {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {p1 : ℕ} (hp1k : p1 < R.k) :
    (arc (fun i => ps P i) (2 * p1 + 1) (2 * (R.k - p1) - 1)).Inj := by
  have hPpath := (SPrep.rec_hsucc R).1.1
  apply arc_inj
  · intro q hq0 hq1
    exact nbr_of_isPath hPpath (i := q / 2) (by
      have := SPrep.rec_kP R
      omega)
  · intro i i' hi0 hi1 hj0 hj1 heq
    exact hPpath.2 i i'
      (by have := SPrep.rec_kP R; omega)
      (by have := SPrep.rec_kP R; omega) heq

private theorem type2_AC_disjoint {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P)
    (hnot1 : ¬ Type1Closure R) {p1 : ℕ} (hp1k : p1 < R.k) :
    ∀ q,
      (arc (fun i => ps (TRef R) i) (2 * R.k) (2 * R.D.length)).Mem q →
      (arc (fun i => ps P i) (2 * p1 + 1) (2 * (R.k - p1) - 1)).Mem q → False := by
  intro q hA hC
  rcases arc_mem.1 hA with ⟨qA, hA0, hA1, hAq⟩
  rcases arc_mem.1 hC with ⟨qC, hC0, hC1, hCq⟩
  have hqC : qC < 2 * R.k := by omega
  have heq : dpt (fun i => ps (TRef R) i) qA =
      dpt (fun i => ps (TRef R) i) qC := by
    calc
      dpt (fun i => ps (TRef R) i) qA = q := hAq
      _ = dpt (fun i => ps P i) qC := hCq.symm
      _ = dpt (fun i => ps (TRef R) i) qC := dpt_P_TRef_of_lt R hqC
  have hAdjA : Curve.Nbr
      (ps (TRef R) (qA / 2)) (ps (TRef R) (qA / 2 + 1)) :=
    TRef_arc_adj R (q := qA / 2) (by omega) (by omega)
  have hAdjC : Curve.Nbr
      (ps (TRef R) (qC / 2)) (ps (TRef R) (qC / 2 + 1)) := by
    rw [TRef_ps_le R (by omega), TRef_ps_le R (by omega)]
    exact nbr_of_isPath (SPrep.rec_hsucc R).1.1 (i := qC / 2)
      (by have := SPrep.rec_kP R; omega)
  rcases dpt_eq (fun i => ps (TRef R) i) hAdjA hAdjC heq with
    ⟨i, i', eA, eC, hcell⟩ |
      ⟨i, i', eA, eC, hsame | hrev⟩
  · have hm := TRef_prefix_eq_only R hnot1
      (i := i) (j := i') (by omega) (by omega) (by omega) hcell
    omega
  · have hm := TRef_prefix_eq_only R hnot1
      (i := i) (j := i') (by omega) (by omega) (by omega) hsame.1
    omega
  · have hm1 := TRef_prefix_eq_only R hnot1
      (i := i) (j := i' + 1) (by omega) (by omega) (by omega) hrev.1
    have hm2 := TRef_prefix_eq_only R hnot1
      (i := i + 1) (j := i') (by omega) (by omega) (by omega) hrev.2
    omega

omit [DecidableEq Label] in
private theorem open_vert_bounds {x y0 y1 : ℤ} (hgap : y0 + 2 ≤ y1) {q : Point}
    (hq : (vert x (y0 + 1) 1 ((y1 - y0 - 1).toNat)).Mem q) :
    q.1 = x ∧ y0 < q.2 ∧ q.2 < y1 := by
  rw [vert_mem] at hq
  rcases hq with ⟨i, hi, rfl⟩
  have hcast : ((y1 - y0 - 1).toNat : ℤ) = y1 - y0 - 1 := by omega
  have hiZ : (i : ℤ) < ((y1 - y0 - 1).toNat : ℤ) := by exact_mod_cast hi
  rw [hcast] at hiZ
  simp only [Prod.fst, Prod.snd]
  constructor
  · trivial
  · push_cast
    omega

/-! ## The type-2 half-edge curve -/

private theorem type2_escape_from_last_contact {S : System 2 Label} {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    {P : List (PTile Label)} (R : Record S m P) {X : List (PTile Label)}
    (hX : HSuccessful S m X)
    (hpre : ∀ i, i ≤ R.k → tl X i = tl P i)
    (hsucc : ps X (R.k + 1) = ps R.D 0)
    (hvis : Visible X R.k)
    (hl : y (ell2 S m) X 1 = y (ell2 S m) P 1)
    (hnot1 : ¬ Type1Closure R) (h2 : Type2Closure R)
    {e a : ℕ} (ha : a + 2 ≤ R.D.length)
    (he0 : R.k + 1 ≤ e) (he1 : e + 1 < X.length)
    (hcontact : ps X e = ps (Epre R) (R.k + 1 + a))
    (hafter : ∀ y' i, e < y' → y' < X.length → i < (Epre R).length →
      ps X y' ≠ ps (Epre R) i) :
    (tauIndex
        (ps (TRef R) (R.k + 1 + a - 1) -
          ps (TRef R) (R.k + 1 + a))
        (ps (TRef R) (R.k + 1 + a + 1) -
          ps (TRef R) (R.k + 1 + a)) <
      tauIndex
        (ps (TRef R) (R.k + 1 + a - 1) -
          ps (TRef R) (R.k + 1 + a))
        (ps X (e + 1) - ps (TRef R) (R.k + 1 + a)) ↔
      Profile.sign R.s = 1) := by
  classical
  rcases h2 with ⟨hD2, hlastX, hlastLow⟩
  rcases R.encl with
    ⟨hP, hinc, hkP, hDne, hDpath, hinv, hnoback,
      hEgrows0, hD0, hjoin, hvisE0, hclose0⟩
  have hPpath : IsPath S P := hP.1.1
  have hXpath : IsPath S X := hX.1.1
  have hEpath : IsPath S (Epre R) := SPrep.rec_path R
  obtain ⟨p1, hp1P, hp1dir, hp1E⟩ := SPrep.rec_p1 R
  obtain ⟨v, hv, hvk⟩ := hinc
  have hpv := SPrep.lowest_unique hPpath hp1P hv
  have hp1k : p1 < R.k := by omega

  obtain ⟨yd, hyd⟩ : ∃ yd : ℤ, yd = mid2 R.D (R.D.length - 2) 1 := ⟨_, rfl⟩
  obtain ⟨yp, hyp⟩ : ∃ yp : ℤ, yp = mid2 P p1 1 := ⟨_, rfl⟩
  have hydyp : yd < yp := by
    rw [hyd, hyp]
    exact hlastLow p1 hp1P.1 hp1P.2.1
  have hlastHoriz := SPrep.horiz_of_odd hDpath
    (j := R.D.length - 2) (by omega) (by
      rw [hlastX]
      exact SPrep.ell2_odd S m)
  have hp1Horiz := SPrep.horiz_of_odd hPpath hp1P.1 (by
    rw [hp1P.2.1]
    exact SPrep.ell2_odd S m)
  have hydEven : yd % 2 = 0 := by
    rw [hyd]
    have hl1 : R.D.length - 2 + 1 = R.D.length - 1 := by omega
    have hm : mid2 R.D (R.D.length - 2) 1 =
        ps R.D (R.D.length - 2) 1 + ps R.D (R.D.length - 2 + 1) 1 := by
      unfold mid2
      rfl
    rw [hm, hlastHoriz.1]
    omega
  have hypEven : yp % 2 = 0 := by
    rw [hyp]
    change (ps P p1 1 + ps P (p1 + 1) 1) % 2 = 0
    rw [hp1Horiz.1]
    omega
  have hgap : yd + 2 ≤ yp := by omega

  obtain ⟨nb, hnb⟩ : ∃ nb : ℕ, nb = (yp - yd - 1).toNat := ⟨_, rfl⟩
  have hnbCast : (nb : ℤ) = yp - yd - 1 := by rw [hnb]; omega
  have hnbPos : 0 < nb := by rw [hnb]; omega

  have hp1Erow : mid2 (Epre R) p1 1 = yp := by
    rw [mid2_Epre_P R (by omega), ← hyp]
  rw [Profile.y_one, Profile.y_one] at hl
  have hyP : yOn P (ell2 S m) = (yp : WithTop ℤ) := by
    rw [Profile.yOn_eq hp1P, ← hyp]
  have hyX : yOn X (ell2 S m) = (yp : WithTop ℤ) := hl.trans hyP
  have hNoLowX : ∀ q, q + 1 < X.length → mid2 X q 0 = ell2 S m →
      yp ≤ mid2 X q 1 := by
    intro q hq hx
    have hle := SKey.yOn_le_glue hq hx
    rw [hyX] at hle
    exact WithTop.coe_le_coe.1 hle

  obtain ⟨A, hAdef⟩ : ∃ A : Seg,
      A = arc (fun i => ps (TRef R) i) (2 * R.k) (2 * R.D.length) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : Seg,
      B = vert (ell2 S m) (yd + 1) 1 nb := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C : Seg,
      C = arc (fun i => ps P i) (2 * p1 + 1) (2 * (R.k - p1) - 1) := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : Seg, G = (A.cat B).cat C := ⟨_, rfl⟩

  have hApos : 0 < A.n := by rw [hAdef, arc_n]; omega
  have hBpos : 0 < B.n := by rw [hBdef, vert_n]; exact hnbPos
  have hCpos : 0 < C.n := by rw [hCdef, arc_n]; omega
  have hGpos : 0 < G.n := by rw [hGdef, Seg.cat_n, Seg.cat_n]; omega
  have hG3 : 3 ≤ G.n := by rw [hGdef, Seg.cat_n, Seg.cat_n, hAdef, arc_n]; omega

  have hlastPoint :
      midP (ps (TRef R) (R.k + R.D.length - 1))
        (ps (TRef R) (R.k + R.D.length - 1 + 1)) = (ell2 S m, yd) := by
    have hm := midP_eq_iff_mid2 (TRef R) (R.k + R.D.length - 1)
    rw [hm, TRef_last_mid2 R hD2, hlastX, ← hyd]
  have hp1Point : midP (ps P p1) (ps P (p1 + 1)) = (ell2 S m, yp) := by
    rw [midP_eq_iff_mid2, hp1P.2.1, ← hyp]

  have hAinj : A.Inj := by rw [hAdef]; exact type2_A_inj R hnot1
  have hBinj : B.Inj := by
    rw [hBdef]
    exact vert_inj _ _ _ (Or.inl rfl) _
  have hCinj : C.Inj := by rw [hCdef]; exact type2_C_inj R hp1k

  have hABdisj : ∀ q, A.Mem q → B.Mem q → False := by
    intro q hqa hqb
    rw [hAdef] at hqa
    rw [hBdef, hnb] at hqb
    have hbnd := open_vert_bounds hgap hqb
    rcases arc_pt hqa with hcell | hedge
    · rcases hcell with ⟨i, hi0, hi1, hq⟩
      rw [hq] at hbnd
      have hodd := SPrep.ell2_odd S m
      simp only [Prod.fst] at hbnd
      omega
    · rcases hedge with ⟨i, hi0, hi1, hq⟩
      rw [hq] at hbnd
      obtain ⟨hb1, hb2, hb3⟩ := hbnd
      change mid2 (TRef R) i 0 = ell2 S m at hb1
      change yd < mid2 (TRef R) i 1 at hb2
      change mid2 (TRef R) i 1 < yp at hb3
      by_cases hilast : i = R.k + R.D.length - 1
      · subst i
        have hrow := congrFun (TRef_last_mid2 R hD2) 1
        rw [← hyd] at hrow
        omega
      · have hiE : i + 1 < (Epre R).length := by
          rw [Epre_len R]
          omega
        have hm := mid2_TRef_Epre R hiE
        have hxE : mid2 (Epre R) i 0 = ell2 S m := by
          rw [← congrFun hm 0]
          exact hb1
        have hlow : mid2 (Epre R) p1 1 ≤ mid2 (Epre R) i 1 :=
          SPrep.lowest_le hp1E hiE hxE
        rw [hp1Erow] at hlow
        have hrow := congrFun hm 1
        omega

  have hBCdisj : ∀ q, B.Mem q → C.Mem q → False := by
    intro q hqb hqc
    rw [hBdef, hnb] at hqb
    rw [hCdef] at hqc
    have hbnd := open_vert_bounds hgap hqb
    rcases arc_pt hqc with hcell | hedge
    · rcases hcell with ⟨i, hi0, hi1, hq⟩
      rw [hq] at hbnd
      have hodd := SPrep.ell2_odd S m
      simp only [Prod.fst] at hbnd
      omega
    · rcases hedge with ⟨i, hi0, hi1, hq⟩
      rw [hq] at hbnd
      obtain ⟨hb1, hb2, hb3⟩ := hbnd
      change mid2 P i 0 = ell2 S m at hb1
      change mid2 P i 1 < yp at hb3
      have hiP : i + 1 < P.length := by omega
      have hlow := SPrep.lowest_le hp1P hiP hb1
      rw [← hyp] at hlow
      omega

  have hACdisj : ∀ q, A.Mem q → C.Mem q → False := by
    intro q hqa hqc
    exact type2_AC_disjoint R hnot1 hp1k q (by rwa [hAdef] at hqa) (by rwa [hCdef] at hqc)

  have hGinj : G.Inj := by
    rw [hGdef]
    exact Seg.cat_inj (Seg.cat_inj hAinj hBinj hABdisj) hCinj (by
      intro q hAB hC
      rcases Seg.cat_mem.1 hAB with hA | hB
      · exact hACdisj q hA hC
      · exact hBCdisj q hB hC)

  have hAsteps : A.Steps := by
    rw [hAdef]
    apply arc_steps
    intro q hq0 hq1
    exact TRef_arc_adj R (q := q / 2) (by omega) (by omega)
  have hBsteps : B.Steps := by
    rw [hBdef]
    exact vert_steps _ _ _ (Or.inl rfl) _
  have hCsteps : C.Steps := by
    rw [hCdef]
    apply arc_steps
    intro q hq0 hq1
    exact nbr_of_isPath hPpath (i := q / 2) (by omega)

  have hAlast : A.f (A.n - 1) = (ell2 S m, yd) := by
    rw [hAdef, arc_n, arc_f,
      show 2 * R.k + (2 * R.D.length - 1) =
        2 * (R.k + R.D.length - 1) + 1 by omega,
      dpt_odd, hlastPoint]
  have hBzero : B.f 0 = (ell2 S m, yd + 1) := by
    rw [hBdef, vert_f]
    simp
  have hBlast : B.f (B.n - 1) = (ell2 S m, yp - 1) := by
    rw [hBdef, vert_n, vert_f]
    simp only [Prod.mk.injEq]
    constructor
    · trivial
    · push_cast
      omega
  have hCzero : C.f 0 = (ell2 S m, yp) := by
    rw [hCdef, arc_f, dpt_odd, hp1Point]
  have hClast : C.f (C.n - 1) = midP (ps P (R.k - 1)) (ps P R.k) := by
    rw [hCdef, arc_n, arc_f,
      show 2 * p1 + 1 + (2 * (R.k - p1) - 1 - 1) = 2 * (R.k - 1) + 1 by omega,
      dpt_odd, show R.k - 1 + 1 = R.k by omega]
  have hAzero : A.f 0 = dbl (ps P R.k) := by
    rw [hAdef, arc_f, Nat.add_zero, dpt_even, TRef_ps_le R le_rfl]
  have hABjoin : UnitStep (A.f (A.n - 1)) (B.f 0) := by
    rw [hAlast, hBzero]
    exact unitStep_vert _ _ _ (Or.inl rfl)
  have hBCjoin : UnitStep (B.f (B.n - 1)) (C.f 0) := by
    rw [hBlast, hCzero]
    simpa using unitStep_vert (ell2 S m) (yp - 1) 1 (Or.inl rfl)
  have hCAjoin : UnitStep (C.f (C.n - 1)) (A.f 0) := by
    rw [hClast, hAzero]
    have h := (unitStep_dbl_midP
      (nbr_of_isPath hPpath (i := R.k - 1) (by omega))).2
    rwa [show R.k - 1 + 1 = R.k by omega] at h

  have hABsteps : (A.cat B).Steps :=
    Seg.cat_steps hAsteps hBsteps (fun _ _ => hABjoin)
  have hGsteps : G.Steps := by
    rw [hGdef]
    exact Seg.cat_steps hABsteps hCsteps (fun _ _ => by
      rw [Seg.cat_f_last A B hBpos]
      exact hBCjoin)
  have hABpos : 0 < (A.cat B).n := by rw [Seg.cat_n]; omega
  have hGclose : 0 < G.n → UnitStep (G.f (G.n - 1)) (G.f 0) := by
    intro _
    rw [hGdef, Seg.cat_f_last (A.cat B) C hCpos,
      Seg.cat_f_zero (A.cat B) C hABpos, Seg.cat_f_zero A B hApos]
    exact hCAjoin

  obtain ⟨w, hw⟩ : ∃ w : ClosedWalk, w = G.close hGsteps hGclose := ⟨_, rfl⟩
  have hwlen : w.length = G.n := by rw [hw]; rfl
  have hwv : ∀ j, j < G.n → w.vertex j = G.f j := by
    intro j hj
    rw [hw]
    exact Seg.close_vertex hj
  have hwvis : ∀ q, w.Visits q ↔ G.Mem q := by
    intro q
    rw [hw]
    exact Seg.close_visits hGpos
  have hwmem : ∀ j, G.Mem (w.vertex j) := by
    intro j
    rw [hw]
    exact Seg.close_vertex_mem hGpos j
  have hwsimple : w.IsSimple := by
    rw [hw]
    exact Seg.close_isSimple hG3 hGinj

  have hGfA : ∀ t, t < A.n → G.f t = A.f t := by
    intro t ht
    rw [hGdef, Seg.cat_f_left (A.cat B) C (by rw [Seg.cat_n]; omega),
      Seg.cat_f_left A B ht]
  have hGfB : ∀ t, t < B.n → G.f (A.n + t) = B.f t := by
    intro t ht
    rw [hGdef, Seg.cat_f_left (A.cat B) C (by rw [Seg.cat_n]; omega),
      Seg.cat_f_right A B t]
  have hGfC : ∀ t, G.f (A.n + B.n + t) = C.f t := by
    intro t
    rw [hGdef, show A.n + B.n + t = (A.cat B).n + t by rfl,
      Seg.cat_f_right (A.cat B) C t]

  have hv0 : w.vertex 0 = dbl (ps P R.k) := by
    rw [hwv 0 hGpos, hGfA 0 hApos, hAzero]
  have hv1 : w.vertex 1 = midP (ps P R.k) (ps P (R.k + 1)) := by
    rw [hwv 1 (by omega), hGfA 1 (by rw [hAdef, arc_n]; omega),
      hAdef, arc_f, dpt_odd,
      show R.k + 1 = R.k + 1 + 0 by omega,
      TRef_ps_le R le_rfl, TRef_ps_D_p2m_a92a0caa4467 R (by omega), SPrep.rec_D0 R]
  have hv1coord : w.vertex 1 = (mid2 P R.k 0, mid2 P R.k 1) := by
    rw [hv1, midP_eq_iff_mid2]
  have hsign : Profile.sign R.s = 1 ∨ Profile.sign R.s = -1 := by
    cases R.s <;> simp [Profile.sign]
  have hcoords := SPrep.outputDir_coords R.cut.1.2
  have hdir : w.vertex 1 = ((w.vertex 0).1 + Profile.sign R.s, (w.vertex 0).2) := by
    rw [hv0, hv1]
    simp only [dbl, midP, Prod.mk.injEq]
    constructor <;> omega
  have hline_ne : ell2 S m ≠ mid2 P R.k 0 := by
    intro heq
    have hb := SPrep.rec_beyond R
    rw [← heq] at hb
    simp at hb
  have hfull : Visible (TRef R) R.k := by simpa [TRef] using R.full

  have hray : ∀ j ≤ w.length, (w.vertex j).1 = (w.vertex 1).1 →
      (w.vertex 1).2 ≤ (w.vertex j).2 := by
    intro j hj hx
    have hmem := hwmem j
    rw [hGdef] at hmem
    rw [hv1coord] at hx ⊢
    rcases Seg.cat_mem.1 hmem with hAB | hC
    · rcases Seg.cat_mem.1 hAB with hA | hB
      · rw [hAdef] at hA
        rcases arc_pt hA with hcell | hedge
        · rcases hcell with ⟨i, hi0, hi1, hq⟩
          rw [hq] at hx ⊢
          have hodd := SPrep.rec_k_odd R
          simp only [Prod.fst, Prod.snd] at hx ⊢
          omega
        · rcases hedge with ⟨i, hi0, hi1, hq⟩
          rw [hq] at hx ⊢
          change mid2 (TRef R) i 0 = mid2 P R.k 0 at hx
          change mid2 P R.k 1 ≤ mid2 (TRef R) i 1
          have hiGlue : HasGlue (TRef R) i := by
            unfold HasGlue
            rw [TRef_length_p2m_a92a0caa4467 R]
            omega
          by_cases hik : i = R.k
          · subst i
            rw [congrFun (TRef_mid2_k R) 1]
          · have hnot := hfull.2.2 i hiGlue hik
            by_contra hlt
            apply hnot
            refine ⟨?_, ?_⟩
            · rw [congrFun (TRef_mid2_k R) 0]
              exact hx
            · rw [congrFun (TRef_mid2_k R) 1]
              exact (not_le.mp hlt).le
      · rw [hBdef] at hB
        rcases vert_mem.1 hB with ⟨t, ht, hq⟩
        rw [hq] at hx
        simp only [Prod.fst] at hx
        exact (hline_ne (by omega)).elim
    · rw [hCdef] at hC
      rcases arc_pt hC with hcell | hedge
      · rcases hcell with ⟨i, hi0, hi1, hq⟩
        rw [hq] at hx ⊢
        have hodd := SPrep.rec_k_odd R
        simp only [Prod.fst, Prod.snd] at hx ⊢
        omega
      · rcases hedge with ⟨i, hi0, hi1, hq⟩
        rw [hq] at hx ⊢
        change mid2 P i 0 = mid2 P R.k 0 at hx
        change mid2 P R.k 1 ≤ mid2 P i 1
        have hiGlue : HasGlue P i := by unfold HasGlue; omega
        have hne : i ≠ R.k := by omega
        have hnot := R.cut.1.1.2.2 i hiGlue hne
        by_contra hlt
        apply hnot
        exact ⟨hx, (not_le.mp hlt).le⟩

  have hElow := SPrep.grows_low hbelow (SPrep.rec_grows R) R.low
  have hPtop := SPrep.hsucc_top hbelow hP
  have hPlast := (SKey.hsucc_last hP).2
  have hPbelow : ∀ i, i ≤ R.k → ps P i 1 ≤ hHeight m - 1 := by
    intro i hi
    have ht := hPtop i (by omega)
    rw [hPlast] at ht
    omega
  have hYpLow : yp ≤ 2 * hHeight m - 2 := by
    have h0 := hPbelow p1 (by omega)
    have h1 := hPbelow (p1 + 1) (by omega)
    rw [hyp]
    change ps P p1 1 + ps P (p1 + 1) 1 ≤ 2 * hHeight m - 2
    omega
  have hlow : ∀ j ≤ w.length, (w.vertex j).2 ≤ 2 * hHeight m - 2 := by
    intro j hj
    have hmem := hwmem j
    rw [hGdef] at hmem
    rcases Seg.cat_mem.1 hmem with hAB | hC
    · rcases Seg.cat_mem.1 hAB with hA | hB
      · rw [hAdef] at hA
        rcases arc_pt hA with hcell | hedge
        · rcases hcell with ⟨i, hi0, hi1, hq⟩
          rw [hq]
          have hiE : i < (Epre R).length := by rw [Epre_len R]; omega
          have hh : ps (Epre R) i 1 < hHeight m := hElow i hiE
          rw [← TRef_Epre_ps R hiE] at hh
          simp only [Prod.snd]
          omega
        · rcases hedge with ⟨i, hi0, hi1, hq⟩
          rw [hq]
          simp only [Prod.snd]
          by_cases hilast : i = R.k + R.D.length - 1
          · subst i
            have hrow : ps (TRef R) (R.k + R.D.length - 1) 1 +
                ps (TRef R) (R.k + R.D.length - 1 + 1) 1 = yd := by
              have h := congrFun (TRef_last_mid2 R hD2) 1
              rw [← hyd] at h
              exact h
            omega
          · have hiE : i + 1 < (Epre R).length := by rw [Epre_len R]; omega
            have hiE0 : i < (Epre R).length := by omega
            have h0 : ps (Epre R) i 1 < hHeight m := hElow i hiE0
            have h1 : ps (Epre R) (i + 1) 1 < hHeight m := hElow (i + 1) hiE
            rw [← TRef_Epre_ps R hiE0] at h0
            rw [← TRef_Epre_ps R hiE] at h1
            omega
      · rw [hBdef, hnb] at hB
        have hbnd := open_vert_bounds hgap hB
        omega
    · rw [hCdef] at hC
      rcases arc_pt hC with hcell | hedge
      · rcases hcell with ⟨i, hi0, hi1, hq⟩
        rw [hq]
        simp only [Prod.snd]
        have hh := hPbelow i (by omega)
        omega
      · rcases hedge with ⟨i, hi0, hi1, hq⟩
        rw [hq]
        simp only [Prod.snd]
        have h0 := hPbelow i (by omega)
        have h1 := hPbelow (i + 1) (by omega)
        omega

  obtain ⟨f, hf⟩ : ∃ f : ℕ → MW17.Pos, f = fun t => ps X (e + t) := ⟨_, rfl⟩
  obtain ⟨n, hndef⟩ : ∃ n, n = X.length - 1 - e := ⟨_, rfl⟩
  have hnpos : 1 ≤ n := by rw [hndef]; omega
  have hcontactT : ps X e = ps (TRef R) (R.k + 1 + a) :=
    hcontact.trans (TRef_Epre_ps R (by rw [Epre_len R]; omega)).symm
  have hf0 : dbl (f 0) = w.vertex (2 * a + 1 + 1) := by
    rw [hf]
    show dbl (ps X (e + 0)) = w.vertex (2 * a + 1 + 1)
    rw [Nat.add_zero, hcontactT,
      hwv (2 * a + 1 + 1) (by rw [hGdef, Seg.cat_n, Seg.cat_n, hAdef, arc_n]; omega),
      hGfA (2 * a + 1 + 1) (by rw [hAdef, arc_n]; omega),
      hAdef, arc_f,
      show 2 * R.k + (2 * a + 1 + 1) = 2 * (R.k + 1 + a) by omega,
      dpt_even]
  have hstep : ∀ j < n, Curve.Nbr (f j) (f (j + 1)) := by
    intro j hj
    rw [hf]
    exact nbr_of_isPath hXpath (i := e + j) (by rw [hndef] at hj; omega)
  have htailOff : ∀ j, 1 ≤ j → j ≤ n → ∀ i, i < (Epre R).length →
      f j ≠ ps (Epre R) i := by
    intro j hj1 hjn i hi
    rw [hf]
    exact hafter (e + j) i (by omega) (by rw [hndef] at hjn; omega) hi
  have hNoLowF : ∀ j, j < n →
      (midP (f j) (f (j + 1))).1 = ell2 S m →
      yp ≤ (midP (f j) (f (j + 1))).2 := by
    intro j hj hx
    have hlen : e + j + 1 < X.length := by rw [hndef] at hj; omega
    have hx' : mid2 X (e + j) 0 = ell2 S m := by
      rw [hf] at hx
      simpa [midP, mid2, show e + (j + 1) = e + j + 1 by omega] using hx
    have hh := hNoLowX (e + j) hlen hx'
    rw [hf]
    simpa [midP, mid2, show e + (j + 1) = e + j + 1 by omega] using hh

  have hcell : ∀ j, 1 ≤ j → j ≤ n → ¬ w.Visits (dbl (f j)) := by
    intro j hj1 hjn hv
    have hmem : G.Mem (dbl (f j)) := (hwvis _).1 hv
    rw [hGdef] at hmem
    rcases Seg.cat_mem.1 hmem with hAB | hC
    · rcases Seg.cat_mem.1 hAB with hA | hB
      · rw [hAdef] at hA
        rcases arc_pt hA with hcell | hedge
        · rcases hcell with ⟨i, hi0, hi1, hq⟩
          have heq : dbl (f j) = dbl (ps (TRef R) i) := by simpa [dbl] using hq
          have hpos := dbl_inj heq
          have hiE : i < (Epre R).length := by rw [Epre_len R]; omega
          apply htailOff j hj1 hjn i hiE
          rw [← TRef_Epre_ps R hiE]
          exact hpos
        · rcases hedge with ⟨i, hi0, hi1, hq⟩
          have hn := TRef_arc_adj R (q := i) (by omega) (by omega)
          exact (dbl_ne_midP hn) (by simpa [dbl, midP] using hq)
      · rw [hBdef, hnb] at hB
        have hbnd := open_vert_bounds hgap hB
        have hodd := SPrep.ell2_odd S m
        simp only [dbl, Prod.fst] at hbnd
        omega
    · rw [hCdef] at hC
      rcases arc_pt hC with hcell | hedge
      · rcases hcell with ⟨i, hi0, hi1, hq⟩
        have heq : dbl (f j) = dbl (ps P i) := by simpa [dbl] using hq
        have hpos := dbl_inj heq
        have hiK : i ≤ R.k := by omega
        have hiE : i < (Epre R).length := by rw [Epre_len R]; omega
        apply htailOff j hj1 hjn i hiE
        rw [Epre_ps_le R hiK]
        exact hpos
      · rcases hedge with ⟨i, hi0, hi1, hq⟩
        have hn := nbr_of_isPath hPpath (i := i) (by omega)
        exact (dbl_ne_midP hn) (by simpa [dbl, midP] using hq)

  have hmid : ∀ j < n, ¬ w.Visits (midP (f j) (f (j + 1))) := by
    intro j hj hv
    have hmem : G.Mem (midP (f j) (f (j + 1))) := (hwvis _).1 hv
    rw [hGdef] at hmem
    rcases Seg.cat_mem.1 hmem with hAB | hC
    · rcases Seg.cat_mem.1 hAB with hA | hB
      · rw [hAdef] at hA
        rcases arc_pt hA with hcell | hedge
        · rcases hcell with ⟨i, hi0, hi1, hq⟩
          have hn := hstep j hj
          exact (dbl_ne_midP hn) (by simpa [dbl, midP] using hq.symm)
        · rcases hedge with ⟨i, hi0, hi1, hq⟩
          have heq : midP (f j) (f (j + 1)) =
              midP (ps (TRef R) i) (ps (TRef R) (i + 1)) := by
            simpa [midP] using hq
          by_cases hilast : i = R.k + R.D.length - 1
          · subst i
            have hpt : midP (f j) (f (j + 1)) = (ell2 S m, yd) :=
              heq.trans hlastPoint
            have hlo := hNoLowF j hj (by rw [hpt])
            have hy : (midP (f j) (f (j + 1))).2 = yd := by rw [hpt]
            omega
          · have hnC := TRef_arc_adj R (q := i) (by omega) (by omega)
            rcases midP_inj (hstep j hj) hnC heq with hsame | hrev
            · have hiE : i + 1 < (Epre R).length := by rw [Epre_len R]; omega
              apply htailOff (j + 1) (by omega) (by omega) (i + 1) hiE
              rw [← TRef_Epre_ps R hiE]
              exact hsame.2
            · have hiE : i < (Epre R).length := by rw [Epre_len R]; omega
              apply htailOff (j + 1) (by omega) (by omega) i hiE
              rw [← TRef_Epre_ps R hiE]
              exact hrev.2
      · rw [hBdef, hnb] at hB
        have hbnd := open_vert_bounds hgap hB
        have hlo := hNoLowF j hj hbnd.1
        omega
    · rw [hCdef] at hC
      rcases arc_pt hC with hcell | hedge
      · rcases hcell with ⟨i, hi0, hi1, hq⟩
        have hn := hstep j hj
        exact (dbl_ne_midP hn) (by simpa [dbl, midP] using hq.symm)
      · rcases hedge with ⟨i, hi0, hi1, hq⟩
        have heq : midP (f j) (f (j + 1)) = midP (ps P i) (ps P (i + 1)) := by
          simpa [midP] using hq
        have hnC := nbr_of_isPath hPpath (i := i) (by omega)
        rcases midP_inj (hstep j hj) hnC heq with hsame | hrev
        · have hiK : i + 1 ≤ R.k := by omega
          have hiE : i + 1 < (Epre R).length := by rw [Epre_len R]; omega
          apply htailOff (j + 1) (by omega) (by omega) (i + 1) hiE
          rw [Epre_ps_le R hiK]
          exact hsame.2
        · have hiK : i ≤ R.k := by omega
          have hiE : i < (Epre R).length := by rw [Epre_len R]; omega
          apply htailOff (j + 1) (by omega) (by omega) i hiE
          rw [Epre_ps_le R hiK]
          exact hrev.2

  have hhigh : hHeight m ≤ f n 1 := by
    rw [hf, hndef]
    show hHeight m ≤ ps X (e + (X.length - 1 - e)) 1
    rw [show e + (X.length - 1 - e) = X.length - 1 by omega,
      (SKey.hsucc_last hX).2]

  have hEsc := Escape.escape w hwsimple (hHeight m) hlow
    (i0 := 0) (by rw [hwlen]; omega) hsign hdir hray
    (r := 2 * a + 1) (by rw [hwlen, hGdef, Seg.cat_n, Seg.cat_n, hAdef, arc_n]; omega)
    f n hf0 hstep hcell hmid hhigh

  have vr0 : w.vertex (2 * a + 1) =
      midP (ps (TRef R) (R.k + 1 + a - 1))
        (ps (TRef R) (R.k + 1 + a)) := by
    rw [hwv (2 * a + 1) (by rw [hGdef, Seg.cat_n, Seg.cat_n, hAdef, arc_n]; omega),
      hGfA (2 * a + 1) (by rw [hAdef, arc_n]; omega),
      hAdef, arc_f,
      show 2 * R.k + (2 * a + 1) = 2 * (R.k + a) + 1 by omega,
      dpt_odd]
    congr 2 <;> omega
  have vr1 : w.vertex (2 * a + 1 + 1) =
      dbl (ps (TRef R) (R.k + 1 + a)) := by
    rw [hwv (2 * a + 1 + 1) (by rw [hGdef, Seg.cat_n, Seg.cat_n, hAdef, arc_n]; omega),
      hGfA (2 * a + 1 + 1) (by rw [hAdef, arc_n]; omega),
      hAdef, arc_f,
      show 2 * R.k + (2 * a + 1 + 1) = 2 * (R.k + 1 + a) by omega,
      dpt_even]
  have vr2 : w.vertex (2 * a + 1 + 1 + 1) =
      midP (ps (TRef R) (R.k + 1 + a))
        (ps (TRef R) (R.k + 1 + a + 1)) := by
    rw [hwv (2 * a + 1 + 1 + 1)
        (by rw [hGdef, Seg.cat_n, Seg.cat_n, hAdef, arc_n]; omega),
      hGfA (2 * a + 1 + 1 + 1) (by rw [hAdef, arc_n]; omega),
      hAdef, arc_f,
      show 2 * R.k + (2 * a + 1 + 1 + 1) =
        2 * (R.k + 1 + a) + 1 by omega,
      dpt_odd]
  have vf1 : f 1 = ps X (e + 1) := by rw [hf]
  rw [vr0, vr1, vr2] at hEsc
  have d0 : Point.ofPosition
      (ps (TRef R) (R.k + 1 + a - 1) - ps (TRef R) (R.k + 1 + a)) =
      midP (ps (TRef R) (R.k + 1 + a - 1))
          (ps (TRef R) (R.k + 1 + a)) -
        dbl (ps (TRef R) (R.k + 1 + a)) := by
    ext <;> simp [midP, dbl, Point.ofPosition] <;> ring
  have d1 : Point.ofPosition
      (ps (TRef R) (R.k + 1 + a + 1) - ps (TRef R) (R.k + 1 + a)) =
      midP (ps (TRef R) (R.k + 1 + a))
          (ps (TRef R) (R.k + 1 + a + 1)) -
        dbl (ps (TRef R) (R.k + 1 + a)) := by
    ext <;> simp [midP, dbl, Point.ofPosition] <;> ring
  have d2 : Point.ofPosition
      (ps X (e + 1) - ps (TRef R) (R.k + 1 + a)) =
      midP (f 0) (f 1) - dbl (ps (TRef R) (R.k + 1 + a)) := by
    have hf0pos : f 0 = ps (TRef R) (R.k + 1 + a) := by
      rw [hf, Nat.add_zero]
      exact hcontactT
    rw [hf0pos, vf1]
    ext <;> simp [midP, dbl, Point.ofPosition] <;> ring
  rw [tauIndex_eq_tauP, tauIndex_eq_tauP, d0, d1, d2]
  exact hEsc

/--
**THE ONE PLANAR WRAPPER.**

This is exactly Lemma T Steps 4--6 in the form consumed by the algebraic
part of Lemma T.
-/
theorem lemmaT_escape_contact {S : System 2 Label} {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    {P : List (PTile Label)} (R : Record S m P) {X : List (PTile Label)}
    (hX : HSuccessful S m X)
    (hpre : ∀ i, i ≤ R.k → tl X i = tl P i)
    (hsucc : ps X (R.k + 1) = ps R.D 0)
    (hvis : Visible X R.k)
    (hl : y (ell2 S m) X 1 = y (ell2 S m) P 1) :
    ∃ e a : ℕ,
      a + 2 ≤ R.D.length ∧
      R.k + 1 ≤ e ∧ e + 1 < X.length ∧
      ps X e = ps (Epre R) (R.k + 1 + a) ∧
      (∀ y' i, e < y' → y' < X.length → i < (Epre R).length →
        ps X y' ≠ ps (Epre R) i) ∧
      (tauIndex
          (ps (TRef R) (R.k + 1 + a - 1) -
            ps (TRef R) (R.k + 1 + a))
          (ps (TRef R) (R.k + 1 + a + 1) -
            ps (TRef R) (R.k + 1 + a)) <
        tauIndex
          (ps (TRef R) (R.k + 1 + a - 1) -
            ps (TRef R) (R.k + 1 + a))
          (ps X (e + 1) - ps (TRef R) (R.k + 1 + a)) ↔
        Profile.sign R.s = 1) := by
  classical
  rcases R.encl with
    ⟨_hP, _hinc, _hk, _hDne, _hDpath, _hinv, _hnoback,
      _hgrows, _hD0, _hjoin, _hvisE, hclose⟩
  have hclose' : Type1Closure R ∨ Type2Closure R := by
    simpa [Type1Closure, Type2Closure] using hclose
  by_cases h1 : Type1Closure R
  · by_cases hdirect : ps R.D (R.D.length - 1) = ps P R.k
    · simpa [ContactConclusion] using
        type1_direct_contact hbelow R hX hpre hsucc hvis hdirect
    · simpa [ContactConclusion] using
        type1_stop_contact hbelow R hX hpre hsucc hvis h1 hdirect
  · have h2 : Type2Closure R := hclose'.resolve_left h1
    obtain ⟨e, a, ha, he0, he1, hcontact, hafter⟩ :=
      record_last_contact R hX hpre hsucc hvis
    refine ⟨e, a, ha, he0, he1, hcontact, hafter, ?_⟩
    exact type2_escape_from_last_contact hbelow R hX hpre hsucc hvis hl
      h1 h2 ha he0 he1 hcontact hafter

end MW17.LemmaTN

end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.SStmt
import Lemmas.DLastContact
import Lemmas.Escape
import Lemmas.TEscape
-/
/- Source Lemmas.LemmaT; source SHA256 bdddcba728285514300e665850aee79d250b80f4fc41224eae882489d4407342 -/
section
set_option autoImplicit false


/-!
# Lemma T (transfer)

UNCOMPILED for Lean 4.30.0 / Mathlib
c5ea00351c28e24afc9f0f84379aa41082b1188f.

There is exactly one unfinished declaration below, `lemmaT_escape_contact`.
It is the record-level wrapper for the already-proved planar APIs
`StopGeo.stop_geo` and `Escape.escape`.
-/

namespace MW17.LemmaTN

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry
open MW17 MW17.Profile MW17.LemmaS

variable {Label : Type*} [DecidableEq Label]

/-- The reference prefix through `D_a`. -/
def TBranch {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) (a : ℕ) : List (PTile Label) :=
  P.take (R.k + 1) ++ R.D.take (a + 1)





omit [DecidableEq Label] in
private theorem ps_take_eq {P : List (PTile Label)} {n i : ℕ}
    (hi : i < n) (hn : n ≤ P.length) :
    ps (P.take n) i = ps P i := by
  have hit : i < (P.take n).length := by
    simp only [List.length_take, Nat.min_eq_left hn]
    exact hi
  have h : tl (P.take n) i = tl P i :=
    calc
      tl (P.take n) i = tl (P.take n ++ P.drop n) i :=
        (SKey.tl_prefix (F := P.take n) (T := P.drop n) hit).symm
      _ = tl P i := by rw [List.take_append_drop]
  exact congrArg Prod.fst h

omit [DecidableEq Label] in
private theorem take_succ_tl {P : List (PTile Label)} {i : ℕ}
    (hi : i < P.length) :
    P.take (i + 1) = P.take i ++ [tl P i] := by
  calc
    P.take (i + 1) = P.take i ++ [P[i]] :=
      (List.take_concat_get' P i hi).symm
    _ = P.take i ++ [tl P i] := by
      have h : tl P i = P[i] := List.getD_eq_getElem P default hi
      rw [h]

private theorem take_dropLast_eq_take_p2m_45dbee9642f2 {β : Type*} (l : List β) {n : ℕ}
    (h : n < l.length) :
    l.dropLast.take n = l.take n := by
  induction l generalizing n with
  | nil => simp at h
  | cons x xs ih =>
      cases n with
      | zero => simp
      | succ n =>
          cases xs with
          | nil => simp at h
          | cons y ys =>
              simp only [List.dropLast_cons_cons, List.take_succ_cons,
                List.cons.injEq, true_and]
              exact ih (by simpa using h)

private theorem TRef_length_p2m_45dbee9642f2 {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) :
    (TRef R).length = R.k + 1 + R.D.length := by
  have hk := SPrep.rec_kP R
  unfold TRef
  simp only [List.length_append, List.length_take]
  omega



private theorem Epre_take_branch {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {a : ℕ}
    (ha : a + 2 ≤ R.D.length) :
    (Epre R).take (R.k + 1 + a + 1) = TBranch R a := by
  have hk := SPrep.rec_kP R
  have hPtake : (P.take (R.k + 1)).length = R.k + 1 := by
    simp only [List.length_take]; omega
  unfold Epre TBranch
  rw [List.take_append]
  rw [List.take_of_length_le (by omega), hPtake,
    show R.k + 1 + a + 1 - (R.k + 1) = a + 1 by omega]
  rw [take_dropLast_eq_take_p2m_45dbee9642f2 R.D (by omega)]

private theorem TRef_take_branch {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {a : ℕ}
    (ha : a + 2 ≤ R.D.length) :
    (TRef R).take (R.k + 1 + a + 1) = TBranch R a := by
  have hk := SPrep.rec_kP R
  have hPtake : (P.take (R.k + 1)).length = R.k + 1 := by
    simp only [List.length_take]; omega
  unfold TRef TBranch
  rw [List.take_append]
  rw [List.take_of_length_le (by omega), hPtake,
    show R.k + 1 + a + 1 - (R.k + 1) = a + 1 by omega]

private theorem TRef_ps_D_p2m_45dbee9642f2 {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {a : ℕ}
    (ha : a < R.D.length) :
    ps (TRef R) (R.k + 1 + a) = ps R.D a := by
  unfold TRef ps
  rw [ClaimU.tl_take_append_gt P R.D
    (k := R.k) (j := R.k + 1 + a) (by have := SPrep.rec_kP R; omega) (by omega)]
  rw [show R.k + 1 + a - (R.k + 1) = a by omega]

/-- Convert the turn-order equality used by the geometric lemmas into the
`TurnsFrom` predicate required by `Record.turn`. -/
private theorem turnsFrom_of_cmp {S : System 2 Label} {s : Side}
    {Q Ref : List (PTile Label)} {i : ℕ}
    (hi0 : 0 < i) (hiQ : i + 1 < Q.length)
    (hiRef : i + 1 < Ref.length)
    (hprefix : Q.take (i + 1) = Ref.take (i + 1))
    (hcorner : IsPath S (Ref.take (i + 1) ++ [tl Q (i + 1)]))
    (hprop : 0 < tauIndex (ps Ref (i - 1) - ps Ref i)
      (ps Ref (i + 1) - ps Ref i))
    (htail : 0 < tauIndex (ps Ref (i - 1) - ps Ref i)
      (ps Q (i + 1) - ps Ref i))
    (hne : tauIndex (ps Ref (i - 1) - ps Ref i)
        (ps Ref (i + 1) - ps Ref i) ≠
      tauIndex (ps Ref (i - 1) - ps Ref i)
        (ps Q (i + 1) - ps Ref i))
    (hcmp : (tauIndex (ps Ref (i - 1) - ps Ref i)
          (ps Ref (i + 1) - ps Ref i) <
        tauIndex (ps Ref (i - 1) - ps Ref i)
          (ps Q (i + 1) - ps Ref i) ↔ Profile.sign s = 1)) :
    TurnsFrom S s Q Ref := by
  refine ⟨i, hiQ, hprefix, ?_⟩
  cases s with
  | plus =>
      refine ⟨hi0, hiRef, hcorner, hprop, ?_⟩
      exact hcmp.2 rfl
  | minus =>
      have hnlt : ¬ tauIndex (ps Ref (i - 1) - ps Ref i)
          (ps Ref (i + 1) - ps Ref i) <
        tauIndex (ps Ref (i - 1) - ps Ref i)
          (ps Q (i + 1) - ps Ref i) := by
        intro hlt
        have hs := hcmp.1 hlt
        norm_num [Profile.sign] at hs
      have hlt : tauIndex (ps Ref (i - 1) - ps Ref i)
          (ps Q (i + 1) - ps Ref i) <
        tauIndex (ps Ref (i - 1) - ps Ref i)
          (ps Ref (i + 1) - ps Ref i) := by
        omega
      exact ⟨hi0, hiRef, hcorner, htail, hlt⟩

/-- Once the geometric wrapper supplies an escaping contact, the rest is
`SP` + visibility preservation + `Record.turn`. -/
private theorem contact_contra {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {X : List (PTile Label)}
    (hX : HSuccessful S m X)
    (hpre : ∀ i, i ≤ R.k → tl X i = tl P i)
    (hsucc : ps X (R.k + 1) = ps R.D 0)
    (hvis : Visible X R.k)
    (hl : y (ell2 S m) X 1 = y (ell2 S m) P 1)
    (hcomp : ¬ ConflictsWith X (TypedWord.asm (Epre R)))
    {e a : ℕ} (ha : a + 2 ≤ R.D.length)
    (he0 : R.k + 1 ≤ e) (he1 : e + 1 < X.length)
    (hcontact : ps X e = ps (Epre R) (R.k + 1 + a))
    (hafter : ∀ y' i, e < y' → y' < X.length → i < (Epre R).length →
      ps X y' ≠ ps (Epre R) i)
    (hturn :
      (tauIndex
          (ps (TRef R) (R.k + 1 + a - 1) -
            ps (TRef R) (R.k + 1 + a))
          (ps (TRef R) (R.k + 1 + a + 1) -
            ps (TRef R) (R.k + 1 + a)) <
        tauIndex
          (ps (TRef R) (R.k + 1 + a - 1) -
            ps (TRef R) (R.k + 1 + a))
          (ps X (e + 1) - ps (TRef R) (R.k + 1 + a)) ↔
        Profile.sign R.s = 1)) : False := by
  classical

  obtain ⟨i, hi⟩ : ∃ i : ℕ, i = R.k + 1 + a := ⟨_, rfl⟩
  rw [← hi] at hcontact hturn

  have hD2 : 2 ≤ R.D.length := by omega
  have hlenE : (Epre R).length = R.k + 1 + (R.D.length - 1) := SPrep.rec_len R
  have hPpath : IsPath S P := (SPrep.rec_hsucc R).1.1
  have hEpath : IsPath S (Epre R) := by
    simpa only [Epre] using SPrep.rec_path R
  have hXpath : IsPath S X := hX.1.1
  have hDpath : IsPath S R.D := R.encl.2.2.2.2.1
  have hnonback := R.encl.2.2.2.2.2.2.1
  have hclose := R.encl.2.2.2.2.2.2.2.2.2.2.2

  have hiE : i < (Epre R).length := by
    have hlenE : (Epre R).length = R.k + 1 + (R.D.length - 1) := SPrep.rec_len R
    rw [hlenE, hi]
    omega
  have hie : e < X.length := by omega
  have hiRef : i + 1 < (TRef R).length := by
    rw [TRef_length_p2m_45dbee9642f2 R, hi]
    omega

  obtain ⟨p, hpP, hpdir, hpE0⟩ := SPrep.rec_p1 R
  have hpE : VisibleGlueOn (Epre R) (ell2 S m) p := by
    simpa only [Epre] using hpE0
  obtain ⟨p0, hp0, hp0k⟩ := R.encl.2.1
  have hpp0 : p = p0 := SPrep.lowest_unique hPpath hpP hp0
  have hpk : p + 1 ≤ R.k := by omega
  have hple : p ≤ R.k := by omega

  have hyX : yOn X (ell2 S m) =
      ((mid2 P p 1 : ℤ) : WithTop ℤ) := by
    have h := hl
    rw [Profile.y_one (ell2 S m) X,
      Profile.y_one (ell2 S m) P, Profile.yOn_eq hpP] at h
    exact h

  have hAsm : TypedWord.asm (Epre R) (ps (Epre R) i) =
      some (tl (Epre R) i).2 :=
    TypedWord.asm_of_mem
      (GrowsProduced.nodup_positions hEpath) (SP.tl_mem hiE)
  have htyped : tl X e = tl (Epre R) i :=
    SKey.tile_eq_of_pos hcomp hie hAsm hcontact

  have hdisj : ∀ y' j, e < y' → y' < X.length → j ≤ i →
      ps X y' ≠ ps (Epre R) j := by
    intro y' j hey hyXlen hji
    exact hafter y' j hey hyXlen (by omega)

  obtain ⟨Q, hQ⟩ : ∃ Q : List (PTile Label),
      Q = DSplice.splice (Epre R) X i e := ⟨_, rfl⟩

  have hQPU0 : HSuccessful S m
      ((Epre R).take (i + 1) ++ X.drop (e + 1)) :=
    SP.sp_mem_PU (SPrep.rec_grows R) R.low hX hiE hie htyped hdisj
  have hQPU : HSuccessful S m Q := by
    rw [hQ]
    simpa only [DSplice.splice] using hQPU0

  have hQform : Q = TBranch R a ++ X.drop (e + 1) := by
    rw [hQ, DSplice.splice]
    rw [show i + 1 = R.k + 1 + a + 1 by omega,
      Epre_take_branch R ha]

  have hQlen : Q.length = i + 1 + (X.length - (e + 1)) := by
    rw [hQ]
    exact DSplice.length_splice (Epre R) X i e hiE
  have hQi1 : i + 1 < Q.length := by
    rw [hQlen]
    omega

  have htakeER : (Epre R).take (i + 1) =
      (TRef R).take (i + 1) := by
    rw [show i + 1 = R.k + 1 + a + 1 by omega,
      Epre_take_branch R ha, TRef_take_branch R ha]
  have htakeQ : Q.take (i + 1) = (Epre R).take (i + 1) := by
    rw [hQ, DSplice.splice]
    have hlen : ((Epre R).take (i + 1)).length = i + 1 := by
      simp only [List.length_take]; omega
    simp [List.take_append, hlen]
  have htakeQRef : Q.take (i + 1) = (TRef R).take (i + 1) :=
    htakeQ.trans htakeER

  have hQtakePath : IsPath S (Q.take (i + 2)) := by
    apply SKey.isPath_prefix
    have htmp : IsPath S (Q.take (i + 2) ++ Q.drop (i + 2)) := by
      rw [List.take_append_drop]
      exact hQPU.1.1
    exact htmp
  have hcorner : IsPath S
      ((TRef R).take (i + 1) ++ [tl Q (i + 1)]) := by
    rw [← htakeQRef]
    rw [← take_succ_tl (P := Q) (i := i + 1) hQi1]
    exact hQtakePath

  have hQnext : ps Q (i + 1) = ps X (e + 1) := by
    rw [hQ]
    have h := DSplice.ps_splice_ge (Epre R) X i e (i + 1)
      hiE hcontact.symm (by omega)
    simpa [show e + (i + 1 - i) = e + 1 by omega] using h

  have hERef : ∀ j, j ≤ i → ps (Epre R) j = ps (TRef R) j := by
    intro j hj
    calc
      ps (Epre R) j = ps ((Epre R).take (i + 1)) j :=
        (ps_take_eq (P := Epre R) (by omega) (by omega)).symm
      _ = ps ((TRef R).take (i + 1)) j := by rw [htakeER]
      _ = ps (TRef R) j :=
        ps_take_eq (P := TRef R) (by omega) (by omega)

  have hprevNbr : Curve.Nbr (ps (TRef R) (i - 1))
      (ps (TRef R) i) := by
    have h := Curve.nbr_of_isPath hEpath (i := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at h
    rw [hERef (i - 1) (by omega), hERef i le_rfl] at h
    exact h
  have hcurD : ps (TRef R) i = ps R.D a := by
    rw [hi]
    exact TRef_ps_D_p2m_45dbee9642f2 R (by omega)
  have hnextD : ps (TRef R) (i + 1) = ps R.D (a + 1) := by
    rw [hi]
    simpa [Nat.add_assoc] using
      (TRef_ps_D_p2m_45dbee9642f2 R (a := a + 1) (by omega))
  have hpropNbr : Curve.Nbr (ps (TRef R) i)
      (ps (TRef R) (i + 1)) := by
    rw [hcurD, hnextD]
    exact Curve.nbr_of_isPath hDpath (i := a) (by omega)
  have htailNbr : Curve.Nbr (ps (TRef R) i) (ps X (e + 1)) := by
    have h := Curve.nbr_of_isPath hXpath (i := e) he1
    rw [hcontact, hERef i le_rfl] at h
    exact h

  have hPrevNeProp : ps (TRef R) (i - 1) ≠
      ps (TRef R) (i + 1) := by
    have hnb : ps (TRef R) ((i - 1) + 2) ≠
        ps (TRef R) (i - 1) := by
      simpa only [TRef] using hnonback (i - 1) (by
        show i - 1 + 2 < (TRef R).length
        rw [TRef_length_p2m_45dbee9642f2 R]
        omega)
    intro h
    apply hnb
    simpa [show i - 1 + 2 = i + 1 by omega] using h.symm

  have hPrevNeTail : ps (TRef R) (i - 1) ≠ ps X (e + 1) := by
    have hoff := hafter (e + 1) (i - 1) (by omega) (by omega) (by omega)
    intro h
    apply hoff
    exact h.symm.trans (hERef (i - 1) (by omega)).symm

  have hPropNeTail : ps (TRef R) (i + 1) ≠ ps X (e + 1) := by
    by_cases hnextE : i + 1 < (Epre R).length
    · have ha' : (a + 1) + 2 ≤ R.D.length := by
        rw [hlenE, hi] at hnextE
        omega
      have htakeER2 : (Epre R).take (i + 2) =
          (TRef R).take (i + 2) := by
        rw [show i + 2 = R.k + 1 + (a + 1) + 1 by omega,
          Epre_take_branch R ha', TRef_take_branch R ha']
      have hmap : ps (Epre R) (i + 1) = ps (TRef R) (i + 1) := by
        calc
          ps (Epre R) (i + 1) =
              ps ((Epre R).take (i + 2)) (i + 1) :=
            (ps_take_eq (P := Epre R) (by omega) (by omega)).symm
          _ = ps ((TRef R).take (i + 2)) (i + 1) := by rw [htakeER2]
          _ = ps (TRef R) (i + 1) :=
            ps_take_eq (P := TRef R) (by omega) (by omega)
      have hoff := hafter (e + 1) (i + 1) (by omega) (by omega) hnextE
      intro h
      apply hoff
      exact h.symm.trans hmap.symm
    · have hiLast : i + 1 = (Epre R).length := by omega
      have haLast : a + 2 = R.D.length := by
        rw [hlenE, hi] at hiLast
        omega
      have hlastD : ps (TRef R) (i + 1) =
          ps R.D (R.D.length - 1) := by
        rw [hnextD]
        congr 1
        omega
      intro hEq
      rcases hclose with htype1 | htype2
      · rcases htype1 with hseed | hprefix
        · have hvac := hX.1.2.2.1 (tl X (e + 1))
            (SP.tl_mem (by omega))
          have hvac' : S.seed (ps R.D (R.D.length - 1)) = none := by
            rw [← hlastD, hEq]
            exact hvac
          exact hseed hvac'
        · obtain ⟨z, hzmem, hzpos⟩ := hprefix
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hzmem
          have hjP : j < P.length := by
            have hk := SPrep.rec_kP R
            simp only [List.length_take] at hj
            omega
          have hjk : j ≤ R.k := by
            simp only [List.length_take] at hj
            omega
          have htakeTile : (P.take (R.k + 1))[j] = tl P j := by
            unfold tl
            rw [List.getD_eq_getElem P default hjP]
            simp
          have hXj : ps X j = (P.take (R.k + 1))[j].1 := by
            change (tl X j).1 = _
            rw [hpre j hjk, ← htakeTile]
          have heqpos : ps X (e + 1) = ps X j := by
            calc
              ps X (e + 1) = ps (TRef R) (i + 1) := hEq.symm
              _ = ps R.D (R.D.length - 1) := hlastD
              _ = (P.take (R.k + 1))[j].1 := hzpos.symm
              _ = ps X j := hXj.symm
          have := hXpath.2 (e + 1) j (by omega) (by omega) heqpos
          omega
      · have haeq : a = R.D.length - 2 := by omega
        have hcurX : ps X e = ps R.D (R.D.length - 2) := by
          calc
            ps X e = ps (Epre R) i := hcontact
            _ = ps (TRef R) i := hERef i le_rfl
            _ = ps R.D a := hcurD
            _ = ps R.D (R.D.length - 2) := by rw [haeq]
        have hnextX : ps X (e + 1) = ps R.D (R.D.length - 1) := by
          calc
            ps X (e + 1) = ps (TRef R) (i + 1) := hEq.symm
            _ = ps R.D (R.D.length - 1) := hlastD
        have hmidEq : mid2 X e = mid2 R.D (R.D.length - 2) := by
          unfold mid2
          rw [hcurX, hnextX]
          congr 2
          omega
        have hline : mid2 X e 0 = ell2 S m := by
          rw [hmidEq]
          exact htype2.2.1
        have hb := SKey.yOn_le_glue he1 hline
        rw [hyX] at hb
        have hbZ : mid2 P p 1 ≤ mid2 X e 1 :=
          WithTop.coe_le_coe.1 hb
        rw [congrFun hmidEq 1] at hbZ
        have hstrict := htype2.2.2 p hpP.1 hpP.2.1
        omega

  have hPropTau : 0 < tauIndex
      (ps (TRef R) (i - 1) - ps (TRef R) i)
      (ps (TRef R) (i + 1) - ps (TRef R) i) :=
    SKey.tau_pos hprevNbr.symm hpropNbr hPrevNeProp
  have hTailTau : 0 < tauIndex
      (ps (TRef R) (i - 1) - ps (TRef R) i)
      (ps Q (i + 1) - ps (TRef R) i) := by
    rw [hQnext]
    exact SKey.tau_pos hprevNbr.symm htailNbr hPrevNeTail
  have hTauNe : tauIndex
        (ps (TRef R) (i - 1) - ps (TRef R) i)
        (ps (TRef R) (i + 1) - ps (TRef R) i) ≠
      tauIndex
        (ps (TRef R) (i - 1) - ps (TRef R) i)
        (ps Q (i + 1) - ps (TRef R) i) := by
    rw [hQnext]
    exact SKey.tau_ne hprevNbr.symm hpropNbr htailNbr
      hPrevNeProp hPrevNeTail hPropNeTail
  have hturnQ :
      (tauIndex
          (ps (TRef R) (i - 1) - ps (TRef R) i)
          (ps (TRef R) (i + 1) - ps (TRef R) i) <
        tauIndex
          (ps (TRef R) (i - 1) - ps (TRef R) i)
          (ps Q (i + 1) - ps (TRef R) i) ↔
        Profile.sign R.s = 1) := by
    rw [hQnext]
    exact hturn

  have hTurnsQ : TurnsFrom S R.s Q (TRef R) :=
    turnsFrom_of_cmp (s := R.s) (Q := Q) (Ref := TRef R)
      (i := i) (by omega) hQi1 hiRef htakeQRef hcorner
      hPropTau hTailTau hTauNe hturnQ

  have hXEk : ps X R.k = ps (Epre R) R.k := by
    calc
      ps X R.k = ps P R.k := congrArg Prod.fst (hpre R.k le_rfl)
      _ = ps (Epre R) R.k := (SPrep.rec_ps_le R le_rfl).symm
  have hXEk1 : ps X (R.k + 1) = ps (Epre R) (R.k + 1) := by
    calc
      ps X (R.k + 1) = ps R.D 0 := hsucc
      _ = ps P (R.k + 1) := SPrep.rec_D0 R
      _ = ps (Epre R) (R.k + 1) :=
        (SPrep.rec_ps_succ R hD2).symm
  have hQvis : Visible Q R.k := by
    rw [hQ]
    exact DSplice.splice_visible (Epre R) X i e R.k hiE
      hcontact.symm (by omega) (by omega) hXEk hXEk1
      (SPrep.rec_visE R) hvis

  have hEpMid : mid2 (Epre R) p = mid2 P p := by
    have h1 : ps (Epre R) p = ps P p := SPrep.rec_ps_le R hple
    have h2 : ps (Epre R) (p + 1) = ps P (p + 1) := SPrep.rec_ps_le R hpk
    unfold mid2
    rw [h1, h2]

  have hnotLowerQ : ¬ LowerVisibleGlueOnEll S m Q P := by
    rintro ⟨g, hgQ, hall⟩
    have hstrict := hall p hpP
    by_cases hgi : g < i
    · have hmidQ : mid2 Q g = mid2 (Epre R) g := by
        rw [hQ]
        exact DSplice.mid2_splice_lt (Epre R) X i e g hiE hgi
      have hgE : g + 1 < (Epre R).length := by omega
      have hgline : mid2 (Epre R) g 0 = ell2 S m := by
        calc
          mid2 (Epre R) g 0 = mid2 Q g 0 := congrFun hmidQ.symm 0
          _ = ell2 S m := hgQ.2.1
      have hle := SPrep.lowest_le hpE hgE hgline
      have hbase : mid2 (Epre R) p 1 = mid2 P p 1 :=
        congrFun hEpMid 1
      have hstrict' : mid2 (Epre R) g 1 < mid2 P p 1 := by
        rw [← congrFun hmidQ 1]
        exact hstrict
      omega
    · have hig : i ≤ g := Nat.le_of_not_gt hgi
      have hmidQ : mid2 Q g = mid2 X (e + (g - i)) := by
        rw [hQ]
        exact DSplice.mid2_splice_ge (Epre R) X i e g hiE
          hcontact.symm hig
      have hgX : e + (g - i) + 1 < X.length := by
        have hglen : g + 1 < Q.length := hgQ.1
        rw [hQlen] at hglen
        omega
      have hgline : mid2 X (e + (g - i)) 0 = ell2 S m := by
        calc
          mid2 X (e + (g - i)) 0 = mid2 Q g 0 :=
            congrFun hmidQ.symm 0
          _ = ell2 S m := hgQ.2.1
      have hle := SKey.yOn_le_glue hgX hgline
      rw [hyX] at hle
      have hleZ : mid2 P p 1 ≤ mid2 X (e + (g - i)) 1 :=
        WithTop.coe_le_coe.1 hle
      have hstrict' : mid2 X (e + (g - i)) 1 < mid2 P p 1 := by
        rw [← congrFun hmidQ 1]
        exact hstrict
      omega

  have hPUform : HSuccessful S m
      (TBranch R a ++ X.drop (e + 1)) := by
    rw [← hQform]
    exact hQPU
  have hTurnsForm : TurnsFrom S R.s
      (TBranch R a ++ X.drop (e + 1)) (TRef R) := by
    rw [← hQform]
    exact hTurnsQ
  have hVisForm : Visible (TBranch R a ++ X.drop (e + 1)) R.k := by
    rw [← hQform]
    exact hQvis
  have hNotLowerForm : ¬ LowerVisibleGlueOnEll S m
      (TBranch R a ++ X.drop (e + 1)) P := by
    rw [← hQform]
    exact hnotLowerQ

  have hR3 := R.turn (X.drop (e + 1)) a ha
    (by simpa only [TBranch] using hPUform)
    (by simpa only [TBranch, TRef] using hTurnsForm)
  rcases hR3 with hnvis | hlower
  · exact hnvis (by simpa only [TBranch] using hVisForm)
  · exact hNotLowerForm (by simpa only [TBranch] using hlower)

/-- **Lemma T (transfer)**, exactly the requested statement. -/
theorem lemma_T {S : System 2 Label} {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    {P : List (PTile Label)} (R : Record S m P) {X : List (PTile Label)}
    (hX : HSuccessful S m X)
    (hpre : ∀ i, i ≤ R.k → tl X i = tl P i)
    (hsucc : ps X (R.k + 1) = ps R.D 0)
    (hvis : Visible X R.k)
    (hl : y (ell2 S m) X 1 = y (ell2 S m) P 1) :
    ConflictsWith X (TypedWord.asm (Epre R)) := by
  classical
  by_contra hcomp
  obtain ⟨e, a, ha, he0, he1, hcontact, hafter, hturn⟩ :=
    lemmaT_escape_contact hbelow R hX hpre hsucc hvis hl
  exact contact_contra R hX hpre hsucc hvis hl hcomp
    ha he0 he1 hcontact hafter hturn

end MW17.LemmaTN

end

open Tile Tile.ATAM Tile.Geometry Tile.Blocks MW17

theorem solution.{v} : MW17.P2MStage1Draft.node_T.{v} := by
  intro Label inst S m hbelow P s k D hfields X hX hpre hsucc hvis hy
  rcases hfields with ⟨hvisP, hencl, hlow, hsame, hturn, hcut, hfull, hclear⟩
  cases s with
  | plus =>
    let r : MW17.Record S m P := ⟨.plus, k, D, hvisP, hencl, hlow, hsame, hturn, hcut, hfull, hclear⟩
    exact MW17.LemmaTN.lemma_T hbelow r hX hpre hsucc hvis hy
  | minus =>
    let r : MW17.Record S m P := ⟨.minus, k, D, hvisP, hencl, hlow, hsame, hturn, hcut, hfull, hclear⟩
    exact MW17.LemmaTN.lemma_T hbelow r hX hpre hsucc hvis hy
