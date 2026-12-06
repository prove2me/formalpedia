-- Prove2me | solution 1 for MW17.stage2_geometry15
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-13T08:39:49.405359+00:00
-- url     : https://prove2.me/submissions/013af7f8-bef5-46ba-ba16-24e828f02b40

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
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.Range
import Definitions.hex_a9.hex_f0.Def_Tile_Simulation_Dynamics_r3
import Definitions.hex_c9.hex_3e.Def_Tile_Simulation_CleanConfinement_r3
import Definitions.hex_e4.hex_ed.Def_Tile_ATAM_Replay_r3
import Definitions.hex_7d.hex_7b.Def_Tile_ATAM_System_r3
import Definitions.hex_31.hex_2f.Def_Tile_ATAM_Terminal_r3
import Definitions.hex_ad.hex_ef.Def_Tile_Simulation_Productions_r3
import Definitions.hex_70.hex_d2.Def_Tile_Simulation_IntrinsicUniversality_r3
import Mathlib.Tactic.Linarith
import Definitions.hex_ce.hex_9b.Def_Tile_ATAM_SingletonRoot_r3
import Definitions.hex_5d.hex_07.Def_Tile_ATAM_Transitivity_r3
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Int.Interval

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

































end ClosedWalk



/-! ### GEO2: side parity along a simple cycle -/





section CellValues
















end CellValues







namespace ClosedWalk





















end ClosedWalk



end Planar
end Geometry
end Tile












end

/- Original source header (imports hoisted; attribution retained):
import Tile.Geometry.Planar.CycleParity
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.Range
-/
/- Source Tile.Geometry.LatticePath; source SHA256 91fa2b9e86ba98186c6c50f65f0ea143336f5a52c3e91354f68b2358d036e588 -/
section
set_option autoImplicit false


/-!
# Position paths, rays and the simple connector (GEO9)

Plan §7.2 row `Geometry/LatticePath` (*position path / ray*: positions only, consecutive
`Adjacent`, `Nodup`; an `ℕ →` analogue) and §7.10 row `Geometry/LatticePath`
(declaration `simpleConnector_avoidsOpenArc` [GEO9]; contract: *allowed vertices and edges;
cycle adapter needs disjoint interiors and no common edge; `a ≥ p+2` sufficient, not
necessary*).  Paper source: C2.conn / GEO9 in F r02 §C.3, P r02 C11, P r03 C6; the
connector-versus-cycle correction P r07 A6 (a one-edge arc can be retraced); the frozen
binders D r08 C4 (`simpleConnector_avoidsOpenArc`); the round-9/10 qualification that
`a ≥ p+2` is sufficient but not necessary (F withdrew its "iff", P's square).

Mathematics.

* A **lattice path** is a nonempty list of positions, consecutive entries grid-adjacent, with
  no repeated position.  Its *interior* is the list without its two ends, its *bonds* the
  consecutive pairs.  A **lattice ray** is an injective `ℕ`-indexed sequence with adjacent
  consecutive terms; its prefixes are lattice paths.
* An **allowed graph** is a set of allowed vertices together with a set of allowed edges,
  every allowed edge a grid edge between allowed vertices.  It is *connected* when any two
  allowed vertices are joined by a walk along allowed edges.
* **GEO9.** If the allowed graph is connected, `u`, `v` are allowed and the open arc `A`
  (its interior vertices) avoids the allowed vertices, then there is a simple connector from
  `u` to `v` all of whose bonds are allowed edges, hence all of whose vertices are allowed
  and miss the open arc.  Proof: take a walk and erase its loops (Mathlib's `Walk.toPath`).
* **Cycle adapter.** A connector `C` from `u` to `v ≠ u` and a closing simple arc `A` from
  `v` to `u` whose interiors are disjoint and which share no edge form a nondegenerate
  simple cycle `C ++ interior A`.  Without the edge condition no cycle is claimed: the
  one-edge arc `v → u` and the one-edge connector `u → v` retrace each other.
* **`a ≥ p+2` is sufficient.** If the connector avoids the arc's interior and the arc has at
  least three vertices, every arc edge has an interior endpoint, so no edge is common.
  It is not necessary: P's square (arc `(1,0) → (0,0)`, connector
  `(0,0) → (0,1) → (1,1) → (1,0)`) closes to a simple 4-cycle with a one-edge arc.

A simple cycle on `Position 2` becomes a `Planar.ClosedWalk` with `IsSimple`
(`IsSimpleCycle.toClosedWalk`), so GEO1/GEO2 parity applies to it.

## Exported declarations (plan §7.10 row `Geometry/LatticePath`; node GEO9)

* `Tile.Geometry.LatticePath` (with `head`, `last`, `interior`, `bonds`, `map`,
  `mem_bonds_iff`, `adjacent_of_mem_bonds`, `mem_vertices_of_mem_bonds`,
  `head_not_mem_interior`, `last_not_mem_interior`, `interior_subset`,
  `mem_vertices_cases`, `vertices_eq_cons`, `bonds_map`) — position paths (§7.2, PATH1
  positional, GEO).
* `Tile.Geometry.LatticeRay`, `Tile.Geometry.LatticeRay.prefixPath` — position rays and
  their finite prefixes (§7.2).
* `Tile.Geometry.AllowedGraph`, `Tile.Geometry.AllowedGraph.Connected` — allowed vertices
  and edges (GEO9 binders).
* `Tile.Geometry.simpleConnector_avoidsOpenArc` — **GEO9** connector.
* `Tile.Geometry.noCommonEdge_of_allowed` — no common edge when no arc edge is allowed.
* `Tile.Geometry.LatticePath.bond_endpoint_mem_interior`,
  `Tile.Geometry.noCommonEdge_of_avoids_interior` — the sufficient condition `a ≥ p+2`.
* `Tile.Geometry.IsSimpleCycle`, `Tile.Geometry.connector_arc_isSimpleCycle` — the cycle
  adapter (disjoint interiors, no common edge).
* `Tile.Geometry.IsSimpleCycle.toClosedWalk`, `Tile.Geometry.IsSimpleCycle.toClosedWalk_isSimple`
  — the planar adapter to `Planar.ClosedWalk`.
* List helpers: `Tile.Geometry.mem_zip_tail_iff`, `Tile.Geometry.eq_cons_dropLast_tail`,
  `Tile.Geometry.mem_cases_head_interior_last`, `Tile.Geometry.LatticePath.map_vertices`.
* Example data: `Tile.Geometry.pos2`, `Tile.Geometry.exampleAllowedGraph`,
  `Tile.Geometry.exampleAllowedGraph_connected`, `Tile.Geometry.exampleArc`,
  `Tile.Geometry.squareConnector`, `Tile.Geometry.squareArc`.
* Non-vacuity: `Tile.Geometry.example_geo9_connector` (an explicit allowed graph and
  three-vertex-interior arc satisfying all GEO9 hypotheses, with the connector and the
  6-cycle), `Tile.Geometry.example_square_cycle` (P's square: one-edge arc, nondegenerate
  4-cycle), `Tile.Geometry.example_retrace_not_cycle` (the retraced one-edge arc is no
  simple cycle).
-/

namespace Tile
namespace Geometry

/-! ### Consecutive pairs of a list -/

theorem mem_zip_tail_iff {α : Type*} {l : List α} {s : α × α} :
    s ∈ l.zip l.tail ↔ ∃ i, ∃ h : i + 1 < l.length, s = (l[i], l[i + 1]) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_zip, List.length_tail] at hi
    exact ⟨i, by omega, by simp [List.getElem_zip]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simp; omega, by simp [List.getElem_zip]⟩





/-! ### Lattice paths -/



namespace LatticePath

variable {d : ℕ} (P : LatticePath d)









theorem mem_bonds_iff {s : Position d × Position d} :
    s ∈ P.bonds ↔ ∃ i, ∃ h : i + 1 < P.vertices.length,
      s = (P.vertices[i], P.vertices[i + 1]) :=
  mem_zip_tail_iff

theorem adjacent_of_mem_bonds {s : Position d × Position d} (hs : s ∈ P.bonds) :
    Adjacent s.1 s.2 := by
  obtain ⟨i, hi, rfl⟩ := P.mem_bonds_iff.mp hs
  exact P.chain.getElem i hi













/-- Image of a path under an injective map preserving grid adjacency. -/
def map {d' : ℕ} (f : Position d → Position d') (hf : Function.Injective f)
    (hadj : ∀ p q, Adjacent p q → Adjacent (f p) (f q)) : LatticePath d' where
  vertices := P.vertices.map f
  ne_nil := by simpa using P.ne_nil
  chain := (List.isChain_map f).mpr (P.chain.imp fun _ _ h => hadj _ _ h)
  nodup := P.nodup.map hf

theorem bonds_map {d' : ℕ} (f : Position d → Position d') (hf : Function.Injective f)
    (hadj : ∀ p q, Adjacent p q → Adjacent (f p) (f q)) :
    (P.map f hf hadj).bonds = P.bonds.map (Prod.map f f) := by
  simp only [bonds, map]
  rw [← List.map_tail, List.zip_map]

theorem map_vertices {d' : ℕ} (f : Position d → Position d') (hf : Function.Injective f)
    (hadj : ∀ p q, Adjacent p q → Adjacent (f p) (f q)) :
    (P.map f hf hadj).vertices = P.vertices.map f := rfl



end LatticePath

/-! ### Lattice rays -/





/-! ### Allowed graphs and the connector (GEO9) -/











/-! ### The cycle adapter -/









/-! ### Non-vacuity -/

section Examples

































end Examples

end Geometry
end Tile

end

/- Original source header (imports hoisted; attribution retained):
import Definitions.Def_Tile_Geometry_Grid_r3
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
-/
/- Source Tile.Geometry.Planar.Turn; source SHA256 8f2382a2849168835d7e7a9ee8d2d3823a0684872d80a96422f870a0d28f9211 -/
section
set_option autoImplicit false


/-!
# Planar turns: incoming heading, signed outgoing order, sign transport

Plan §7.2 row `Geometry/Planar/Turn` and §7.10 row `Geometry/Planar/Turn` (contract:
*explicit incoming edge, nonbacktracking alternatives*).  Consumers: the positional part
of ORD1 (MW17 Def. 2.7, right priority), P9.cmp and EC.  Paper source: MW17 Def. 2.6
(turns relative to the clockwise order), F r01 §3.9 ORD1, P r06 (turn signature:
incoming direction and the nonbacktracking outgoing directions), P r07 C2.5 / C1.4, and
D r07 (each trie node has one fixed child order).

Mathematics.  A planar direction is one of `east`, `west`, `north`, `south`.  The heading
of an explicit incoming edge `u → x` (grid-adjacent) is the unique direction `h` with
`x = u + h`.  At `x` the three *nonbacktracking* outgoing directions are those different
from `h.opposite` (the step back to `u`); they are exactly the left turn, straight on, and
the right turn of `h`, in the clockwise order of MW17 Def. 2.6.  For a sign `ε` the signed
outgoing order ranks them

* `ε = positive` (right priority): left `0` < straight `1` < right `2`;
* `ε = negative` (left priority): right `0` < straight `1` < left `2`;

and `signedOutgoingOrder ε h a b` says that `a` and `b` are both nonbacktracking and that
`b` is strictly more `ε`-priority than `a`.  On the three alternatives it is a strict total
order, and changing the sign reverses it.

Sign transport.  A coordinate-axis reflection (`x ↦ -x` for axis `0`, `y ↦ -y` for axis
`1`) maps grid edges to grid edges and headings to reflected headings, and it exchanges
left and right turns; therefore it carries the `ε` order to the `-ε` order
(`signTransport_turn`).  This is a statement about positions only; a typed-system
transport additionally transforms ports, physics, inventory and seed (VIS4 contract).

## Exported declarations (plan §7.10 row `Geometry/Planar/Turn`)

* `Tile.Geometry.Planar.incomingHeading` — heading of an explicit incoming edge
  (§7.10 `incomingHeading`; ORD1 positional), with
  `Tile.Geometry.Planar.incomingHeading_spec`, `Tile.Geometry.Planar.incomingHeading_eq_iff`,
  `Tile.Geometry.Planar.translate_ne_predecessor_iff` (nonbacktracking = not back to the
  predecessor).
* `Tile.Geometry.Planar.signedOutgoingOrder` — the signed order of the nonbacktracking
  alternatives (§7.10 `signedOutgoingOrder`; ORD1 positional, P9.cmp, EC), with
  `Tile.Geometry.Planar.signedOutgoingOrder_irrefl`,
  `Tile.Geometry.Planar.signedOutgoingOrder_asymm`,
  `Tile.Geometry.Planar.signedOutgoingOrder_trans`,
  `Tile.Geometry.Planar.signedOutgoingOrder_trichotomous`,
  `Tile.Geometry.Planar.signedOutgoingOrder_opposite_sign`,
  `Tile.Geometry.Planar.signedOutgoingOrder_strictTotal` (bundled strict total order).
* `Tile.Geometry.Planar.outgoingTurnOrder` — the same order read on an explicit incoming
  edge `u → x` and two outgoing edges `x → y`, `x → z`
  (`Tile.Geometry.Planar.outgoingTurnOrder_iff`).
* `Tile.Geometry.Planar.signTransport_turn` — reflection carries the `ε` order to the
  `-ε` order and headings to reflected headings (§7.10 `signTransport_turn`; VIS4 for
  turns), with `Tile.Geometry.Planar.reflectPosition`,
  `Tile.Geometry.Planar.reflectDirection`, `Tile.Geometry.Planar.reflectPosition_step`,
  `Tile.Geometry.Planar.reflectPosition_translate`,
  `Tile.Geometry.Planar.adjacent_reflect`, `Tile.Geometry.Planar.adjacent_reflect_iff`,
  `Tile.Geometry.Planar.incomingHeading_reflect`,
  `Tile.Geometry.Planar.turnLeft_reflect`, `Tile.Geometry.Planar.turnRight_reflect`,
  `Tile.Geometry.Planar.signedRank_reflect`.
* Supporting definitions: `Tile.Geometry.Planar.east`, `west`, `north`, `south`,
  `direction_cases`, `turnLeft`, `turnRight`, `signedRank`, `nonbacktracking_iff`,
  `signedRank_lt_three`, `signedRank_inj`.
* Non-vacuity: `Tile.Geometry.Planar.example_turn_east` (an explicit east incoming edge
  with left, straight and right continuations, ordered for `ε = positive`) and
  `Tile.Geometry.Planar.example_signTransport` (its mirror image under `x ↦ -x`).
-/

namespace Tile
namespace Geometry
namespace Planar

/-! ### Planar directions and quarter turns -/

/-- `+x`. -/
def east : Direction 2 := ⟨0, .positive⟩
/-- `-x`. -/
def west : Direction 2 := ⟨0, .negative⟩
/-- `+y`. -/
def north : Direction 2 := ⟨1, .positive⟩


theorem direction_cases (e : Direction 2) : e = east ∨ e = west ∨ e = north ∨ e = south := by
  obtain ⟨a, s⟩ := e
  fin_cases a <;> cases s <;> simp [east, west, north, south]

/-- The counterclockwise quarter turn: `east ↦ north ↦ west ↦ south ↦ east`. -/
def turnLeft (e : Direction 2) : Direction 2 :=
  if e.axis = 0 then ⟨1, e.sign⟩ else ⟨0, e.sign.opposite⟩

/-- The clockwise quarter turn: `east ↦ south ↦ west ↦ north ↦ east`. -/
def turnRight (e : Direction 2) : Direction 2 :=
  if e.axis = 0 then ⟨1, e.sign.opposite⟩ else ⟨0, e.sign⟩
























/-! ### The signed outgoing order -/

/-- Rank of the outgoing direction `e` after heading `h`, for the sign `ε`: for
`ε = positive` (right priority) left `0`, straight `1`, right `2`; for `ε = negative`
(left priority) right `0`, straight `1`, left `2`; backtracking `3` in both cases. -/
def signedRank : AxisSign → Direction 2 → Direction 2 → ℕ
  | .positive, h, e =>
      if e = turnLeft h then 0 else if e = h then 1 else if e = turnRight h then 2 else 3
  | .negative, h, e =>
      if e = turnRight h then 0 else if e = h then 1 else if e = turnLeft h then 2 else 3

/-- **Signed outgoing order** (plan §7.10 `signedOutgoingOrder`).  For the heading `h` of
the incoming edge, `signedOutgoingOrder ε h a b` holds when `a` and `b` are nonbacktracking
outgoing directions and `b` is strictly more `ε`-priority than `a` (for `ε = positive`:
`b` lies clockwise after `a`, i.e. turns further right, MW17 Def. 2.6/2.7). -/
def signedOutgoingOrder (ε : AxisSign) (h a b : Direction 2) : Prop :=
  a ≠ h.opposite ∧ b ≠ h.opposite ∧ signedRank ε h a < signedRank ε h b

instance (ε : AxisSign) (h a b : Direction 2) : Decidable (signedOutgoingOrder ε h a b) := by
  unfold signedOutgoingOrder; infer_instance

























/-! ### Heading of an explicit incoming edge -/















/-! ### Coordinate-axis reflections (sign transport) -/

/-- Reflection of a planar position in the coordinate axis `i` (`i = 0`: `x ↦ -x`;
`i = 1`: `y ↦ -y`). -/
def reflectPosition (i : Fin 2) (p : Position 2) : Position 2 :=
  fun j => if j = i then -p j else p j

/-- Reflection of a planar direction in the coordinate axis `i`. -/
def reflectDirection (i : Fin 2) (e : Direction 2) : Direction 2 :=
  if e.axis = i then e.opposite else e

@[simp] theorem reflectPosition_reflectPosition (i : Fin 2) (p : Position 2) :
    reflectPosition i (reflectPosition i p) = p := by
  funext j; unfold reflectPosition; split_ifs <;> simp

@[simp] theorem reflectDirection_reflectDirection (i : Fin 2) (e : Direction 2) :
    reflectDirection i (reflectDirection i e) = e := by
  unfold reflectDirection; split_ifs <;> simp_all



theorem reflectPosition_injective (i : Fin 2) : Function.Injective (reflectPosition i) := by
  intro a b h
  simpa using congrArg (reflectPosition i) h

/-- Reflection of a unit displacement is the displacement of the reflected direction. -/
theorem reflectPosition_step (i : Fin 2) (e : Direction 2) :
    reflectPosition i e.step = (reflectDirection i e).step := by
  obtain ⟨a, s⟩ := e
  funext j
  fin_cases i <;> fin_cases a <;> cases s <;> fin_cases j <;>
    simp [reflectPosition, reflectDirection, Direction.step, Direction.opposite,
      AxisSign.opposite, AxisSign.coefficient, Pi.single_apply]

theorem reflectPosition_translate (i : Fin 2) (v p : Position 2) :
    reflectPosition i (Position.translate v p) =
      Position.translate (reflectPosition i v) (reflectPosition i p) := by
  funext j
  simp only [reflectPosition, Position.translate_apply]
  split_ifs <;> omega

theorem adjacent_reflect (i : Fin 2) {p q : Position 2} (h : Adjacent p q) :
    Adjacent (reflectPosition i p) (reflectPosition i q) := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨reflectDirection i e, by rw [reflectPosition_translate, reflectPosition_step]⟩















/-! ### Non-vacuity -/







end Planar
end Geometry
end Tile

end

/- Original source header (imports hoisted; attribution retained):
import Tile.Geometry.Planar.Turn
import Tile.Geometry.LatticePath
-/
/- Source Tile.Geometry.Planar.Visibility; source SHA256 8c6fb928b04d5cfb22607463490f8c762d40d64946dc22b1dd6e28fbeeab9018 -/
section
set_option autoImplicit false


/-!
# Open-ray visibility (VIS0) and its sign transport (VIS4)

Plan §7.2 row `Geometry/Planar/Visibility` (P's signature: an oriented grid bond, a viewing
direction, an explicit obstacle-segment set; MW17 instance on horizontal bonds, E2) and
§7.10 row `Geometry/Planar/Visibility` (declarations `visible_openRay` [VIS0],
`visible_signTransport` [VIS4]; contract: *explicit obstacles and direction; lowest
crossing only when the path crosses the column*).  Paper source: MW17 Def. 5.1 repaired
(F r01 §3.5 VIS2, P r01 V0: "at half-integer x, horizontal midpoint south visibility ⇔ open
south ray meets no other edge of the embedded path … uniqueness of the lowest crossing"),
the direction/obstacle parameters of F r02 §D / P r02 F12 (MRW20 §2.5.4 fn. 8 adds seed
adjacency segments), the frozen binders P r07 C2.5 / D r08 C4, and P r09/r10 ("existence of
a lowest crossing is conditional on crossing the column").

Geometry on the common 4× microgrid (`Geometry/Planar/Lattice`, plan D9).  A tile bond or
obstacle segment `(a, b)` (grid-adjacent tile positions) is the closed axis-parallel segment
from `4a` to `4b`; a bond `(p, q)` is seen from its midpoint `scale4Midpoint p q`.  The open
ray in direction `e` consists of the microgrid points `m + k·e`, `k > 0`.  Because all
segments are axis-parallel with lattice endpoints and the ray runs along a lattice line from
a lattice point, the real ray meets a real segment exactly when they share a microgrid
point; the definitions below are this discrete form (no real plane, plan §5.2).

* `VisibleFrom O e p q`: the open ray from the midpoint of `(p, q)` in direction `e` meets
  no segment of `O`.  Obstacles and direction are explicit parameters.  The originating
  midpoint itself is excluded (open ray), so the bond may belong to `O`.
* **South rays on horizontal bonds** (`visible_south_iff`): the open south ray from a
  horizontal bond in tile column `c` (between `x = c` and `x = c + 1`) at row `y` meets an
  obstacle segment exactly when that segment is horizontal, in the same column, at a row
  `< y` (vertical segments sit on `x ≡ 0 mod 4`, the ray on `x ≡ 2 mod 4`).
* **VIS0, MW17 instance** (`visible_openRay`): for a simple lattice path with its bonds as
  obstacles, a horizontal bond is south-visible iff its row is strictly least among the
  other horizontal bonds of its column.  If the path crosses the column, the least crossing
  exists and is unique (`lowestCrossing_existsUnique`); without a crossing nothing is
  claimed.  The east/west orientation of the bond is a separate datum
  (`visibleFrom_swap`: visibility does not depend on it).
* **VIS4** (`visible_signTransport`): a coordinate-axis reflection applied to the bond, the
  viewing direction and the obstacles together preserves visibility; it maps lattice paths
  to lattice paths (`LatticePath.reflect`, `obstacles_reflect`), horizontal bonds to
  horizontal bonds (`horizontalAt_reflect_zero`, `horizontalAt_reflect_one`), swaps east
  and west under `x ↦ -x` (`reflectDirection_zero_east`) and left and right turns
  (`signTransport_turn` in `Geometry/Planar/Turn`).  It transports geometry only; a
  typed-system transport also transforms ports, physics, inventory and seed.  The north
  instance `visible_north_iff` is derived from the south instance by VIS4.

## Exported declarations (plan §7.10 row `Geometry/Planar/Visibility`)

* `Tile.Geometry.Planar.Segment`, `Tile.Geometry.Planar.OnSegment`,
  `Tile.Geometry.Planar.OnOpenRay`, `Tile.Geometry.Planar.SegmentHits`,
  `Tile.Geometry.Planar.VisibleFrom`, `Tile.Geometry.Planar.visibleFrom_swap`,
  `Tile.Geometry.Planar.HorizontalAt`, `Tile.Geometry.Planar.horizontalAt_same_edge`,
  `Tile.Geometry.Planar.southRay_hits_iff`, `Tile.Geometry.Planar.visible_south_iff` —
  VIS0 definitions (direction- and obstacle-parametric) and the south-ray arithmetic.
* `Tile.Geometry.Planar.pathObstacles`, `Tile.Geometry.Planar.swap_not_mem_bonds`,
  `Tile.Geometry.Planar.visible_openRay` — **VIS0** (§7.10 `visible_openRay`), MW17 south
  instance on a simple path.
* `Tile.Geometry.Planar.lowestCrossing_existsUnique` — VIS0 lowest crossing, conditional on
  crossing the column.
* `Tile.Geometry.Planar.visible_signTransport` — **VIS4** (§7.10 `visible_signTransport`),
  with `Tile.Geometry.Planar.reflectPoint`, `reflectSegment`, `reflectPoint_reflectPoint`,
  `reflectSegment_reflectSegment`, `scale4Position_reflect`, `scale4Midpoint_reflect`,
  `stepVector_reflect`, `onSegment_reflect`, `onOpenRay_reflect`,
  `reflectSegment_injective`, `reflectPosition_zero_apply`, `reflectPosition_one_apply`,
  `Tile.Geometry.Planar.LatticePath.reflect`, `Tile.Geometry.Planar.obstacles_reflect`,
  `Tile.Geometry.Planar.mem_bonds_reflect`,
  `Tile.Geometry.Planar.horizontalAt_reflect_zero`,
  `Tile.Geometry.Planar.horizontalAt_reflect_one`,
  `Tile.Geometry.Planar.reflectDirection_zero_east`,
  `Tile.Geometry.Planar.reflectDirection_one_north`.
* `Tile.Geometry.Planar.visible_north_iff` — the north instance, obtained by VIS4.
* Supporting: `Tile.Geometry.Planar.position2_ext`, `stepVector_east`, `stepVector_west`,
  `stepVector_north`, `stepVector_south`.
* Non-vacuity: `Tile.Geometry.Planar.examplePath` (the path
  `(0,0) → (1,0) → (1,1) → (0,1)`, with `examplePath_bonds`),
  `Tile.Geometry.Planar.example_visibility` (its bottom
  bond is south-visible and the unique lowest crossing of column `0`, its top bond is not
  south-visible but is north-visible).
-/

namespace Tile
namespace Geometry
namespace Planar

/-! ### Definitions -/















instance (s : Segment) (c r : ℤ) : Decidable (HorizontalAt s c r) := by
  unfold HorizontalAt; infer_instance

theorem position2_ext {a b : Position 2} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  funext j
  fin_cases j
  · exact h0
  · exact h1

/-- Two horizontal bonds in the same column and row are the same edge. -/
theorem horizontalAt_same_edge {s t : Segment} {c r : ℤ} (hs : HorizontalAt s c r)
    (ht : HorizontalAt t c r) : s = t ∨ s = t.swap := by
  obtain ⟨hs1, hs2, hs3⟩ := hs
  obtain ⟨ht1, ht2, ht3⟩ := ht
  rcases hs3 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases ht3 with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · left; exact Prod.ext (position2_ext (by omega) (by omega)) (position2_ext (by omega) (by omega))
  · right; exact Prod.ext (position2_ext (by simp; omega) (by simp; omega))
      (position2_ext (by simp; omega) (by simp; omega))
  · right; exact Prod.ext (position2_ext (by simp; omega) (by simp; omega))
      (position2_ext (by simp; omega) (by simp; omega))
  · left; exact Prod.ext (position2_ext (by omega) (by omega)) (position2_ext (by omega) (by omega))

theorem stepVector_east : stepVector east = (1, 0) := by
  simp [stepVector, east, Point.ofPosition, Direction.step, AxisSign.coefficient]
theorem stepVector_west : stepVector west = (-1, 0) := by
  simp [stepVector, west, Point.ofPosition, Direction.step, AxisSign.coefficient]
theorem stepVector_north : stepVector north = (0, 1) := by
  simp [stepVector, north, Point.ofPosition, Direction.step, AxisSign.coefficient]
theorem stepVector_south : stepVector south = (0, -1) := by
  simp [stepVector, south, Point.ofPosition, Direction.step, AxisSign.coefficient]

/-! ### South rays on horizontal bonds -/

/-- **The south ray meets only horizontal segments of its column below it.**  For a
horizontal bond `(p, q)` in column `c` and a grid-adjacent obstacle `(a, b)`, the open south
ray from the bond midpoint meets the obstacle segment iff the obstacle is a horizontal bond
of column `c` at some row `r < p 1`. -/
theorem southRay_hits_iff {p q a b : Position 2} {c : ℤ} (hpq : HorizontalAt (p, q) c (p 1))
    (hab : Adjacent a b) :
    (∃ x, OnOpenRay (scale4Midpoint p q) south x ∧ SegmentHits (a, b) x) ↔
      ∃ r < p 1, HorizontalAt (a, b) c r := by
  have hs := unitStep_ofPosition_iff.mpr hab
  simp only [UnitStep, Point.ofPosition_fst, Point.ofPosition_snd] at hs
  obtain ⟨-, h2, h3⟩ := hpq
  simp only at h2 h3
  constructor
  · rintro ⟨x, ⟨k, hk, hx1, hx2⟩, hseg⟩
    change OnSegment (scale4Position a) (scale4Position b) x at hseg
    simp only [OnSegment, scale4Position, scale4Midpoint, stepVector_south] at hseg hx1 hx2
    have hx : x.1 = 4 * c + 2 := by omega
    have hy : x.2 < 4 * p 1 := by omega
    obtain ⟨hsx, hsy⟩ := hseg
    have hb1 : b 1 = a 1 := by
      rcases hs with h | h | h | h
      · omega
      · omega
      · exfalso; omega
      · exfalso; omega
    refine ⟨a 1, by omega, ?_⟩
    show a 1 = a 1 ∧ b 1 = a 1 ∧ ((a 0 = c ∧ b 0 = c + 1) ∨ (a 0 = c + 1 ∧ b 0 = c))
    refine ⟨rfl, hb1, ?_⟩
    omega
  · rintro ⟨r, hr, ha1, hb1, hcol⟩
    simp only at ha1 hb1 hcol
    refine ⟨(4 * c + 2, 4 * r), ⟨4 * (p 1 - r), by omega, ?_, ?_⟩, ?_⟩
    · simp only [scale4Midpoint, stepVector_south]; omega
    · simp only [scale4Midpoint, stepVector_south]; omega
    · change OnSegment (scale4Position a) (scale4Position b) _
      simp only [OnSegment, scale4Position]; omega

/-- **South visibility for an arbitrary obstacle set** of grid-adjacent segments: the
horizontal bond `(p, q)` of column `c` is south-visible iff no obstacle is a horizontal bond
of column `c` strictly below it. -/
theorem visible_south_iff (O : Set Segment) (hO : ∀ s ∈ O, Adjacent s.1 s.2)
    {p q : Position 2} {c : ℤ} (hpq : HorizontalAt (p, q) c (p 1)) :
    VisibleFrom O south p q ↔ ∀ s ∈ O, ¬∃ r < p 1, HorizontalAt s c r := by
  constructor
  · intro hv s hs hhit
    obtain ⟨x, hx, hseg⟩ := (southRay_hits_iff (a := s.1) (b := s.2) hpq (hO s hs)).mpr hhit
    exact hv s hs x hx hseg
  · intro h s hs x hx hseg
    exact h s hs ((southRay_hits_iff (a := s.1) (b := s.2) hpq (hO s hs)).mp ⟨x, hx, hseg⟩)

/-! ### VIS0: the MW17 instance on a simple path -/



/-- A simple path never traverses one edge in both orientations. -/
theorem swap_not_mem_bonds (P : LatticePath 2) {s : Segment} (hs : s ∈ P.bonds) :
    s.swap ∉ P.bonds := by
  intro hs'
  obtain ⟨i, hi, rfl⟩ := P.mem_bonds_iff.mp hs
  obtain ⟨j, hj, hji⟩ := P.mem_bonds_iff.mp hs'
  simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hji
  have e1 := (P.nodup.getElem_inj_iff).mp hji.1
  have e2 := (P.nodup.getElem_inj_iff).mp hji.2
  omega

/-- **VIS0** (plan §7.10 `visible_openRay`; MW17 Def. 5.1 repaired, south instance).  A
horizontal bond `(p, q)` of a simple lattice path, lying in column `c`, is visible from the
south — the open south ray from its midpoint meets no bond of the path — iff every other
horizontal bond of the path in column `c` lies strictly above it. -/
theorem visible_openRay (P : LatticePath 2) {p q : Position 2} (hpq : (p, q) ∈ P.bonds)
    {c : ℤ} (hh : HorizontalAt (p, q) c (p 1)) :
    VisibleFrom (pathObstacles P) south p q ↔
      ∀ s ∈ P.bonds, ∀ r, HorizontalAt s c r → s ≠ (p, q) → p 1 < r := by
  rw [visible_south_iff (pathObstacles P) (fun s hs => P.adjacent_of_mem_bonds hs) hh]
  constructor
  · intro h s hs r hr hne
    rcases lt_trichotomy r (p 1) with hlt | heq | hgt
    · exact absurd ⟨r, hlt, hr⟩ (h s hs)
    · subst heq
      rcases horizontalAt_same_edge hr hh with rfl | rfl
      · exact absurd rfl hne
      · exact absurd hs (swap_not_mem_bonds P hpq)
    · exact hgt
  · rintro h s hs ⟨r, hr, hsr⟩
    have hne : s ≠ (p, q) := by
      rintro rfl; exact absurd hsr.1 (by simp only; omega)
    exact absurd (h s hs r hsr hne) (by omega)



/-! ### VIS4: sign transport -/

/-- Reflection of a microgrid point in the coordinate axis `i`. -/
def reflectPoint (i : Fin 2) (x : Point) : Point :=
  if i = 0 then (-x.1, x.2) else (x.1, -x.2)

/-- Reflection of a segment (both endpoints). -/
def reflectSegment (i : Fin 2) (s : Segment) : Segment :=
  (reflectPosition i s.1, reflectPosition i s.2)

@[simp] theorem reflectPoint_reflectPoint (i : Fin 2) (x : Point) :
    reflectPoint i (reflectPoint i x) = x := by
  fin_cases i <;> simp [reflectPoint]

@[simp] theorem reflectSegment_reflectSegment (i : Fin 2) (s : Segment) :
    reflectSegment i (reflectSegment i s) = s := by
  simp [reflectSegment]



theorem reflectPosition_zero_apply (p : Position 2) :
    reflectPosition 0 p 0 = -p 0 ∧ reflectPosition 0 p 1 = p 1 := by
  simp [reflectPosition]



theorem scale4Position_reflect (i : Fin 2) (p : Position 2) :
    scale4Position (reflectPosition i p) = reflectPoint i (scale4Position p) := by
  fin_cases i <;> simp [scale4Position, reflectPoint, reflectPosition]

theorem scale4Midpoint_reflect (i : Fin 2) (p q : Position 2) :
    scale4Midpoint (reflectPosition i p) (reflectPosition i q) =
      reflectPoint i (scale4Midpoint p q) := by
  fin_cases i <;> simp [scale4Midpoint, reflectPoint, reflectPosition] <;> ring

theorem stepVector_reflect (i : Fin 2) (e : Direction 2) :
    stepVector (reflectDirection i e) = reflectPoint i (stepVector e) := by
  unfold stepVector
  rw [← reflectPosition_step]
  fin_cases i <;> simp [Point.ofPosition, reflectPoint, reflectPosition]

theorem onSegment_reflect (i : Fin 2) (a b x : Point) :
    OnSegment (reflectPoint i a) (reflectPoint i b) (reflectPoint i x) ↔ OnSegment a b x := by
  fin_cases i <;> simp only [OnSegment, reflectPoint] <;> simp <;> omega

theorem onOpenRay_reflect (i : Fin 2) (m : Point) (e : Direction 2) (x : Point) :
    OnOpenRay (reflectPoint i m) (reflectDirection i e) (reflectPoint i x) ↔ OnOpenRay m e x := by
  unfold OnOpenRay
  rw [stepVector_reflect]
  fin_cases i <;> rcases direction_cases e with rfl | rfl | rfl | rfl <;>
    simp only [reflectPoint, stepVector_east, stepVector_west, stepVector_north,
      stepVector_south] <;> simp <;>
    exact ⟨fun ⟨k, hk, h1, h2⟩ => ⟨k, hk, by omega, by omega⟩,
      fun ⟨k, hk, h1, h2⟩ => ⟨k, hk, by omega, by omega⟩⟩

/-- **VIS4 — sign transport of visibility** (plan §7.10 `visible_signTransport`).  The
reflection in the coordinate axis `i`, applied together to the bond, the viewing direction
and the obstacle set, preserves visibility in both directions. -/
theorem visible_signTransport (i : Fin 2) (O : Set Segment) (e : Direction 2)
    (p q : Position 2) :
    VisibleFrom (reflectSegment i '' O) (reflectDirection i e) (reflectPosition i p)
        (reflectPosition i q) ↔ VisibleFrom O e p q := by
  have key : ∀ (O : Set Segment) (e : Direction 2) (p q : Position 2), VisibleFrom O e p q →
      VisibleFrom (reflectSegment i '' O) (reflectDirection i e) (reflectPosition i p)
        (reflectPosition i q) := by
    intro O e p q h s hs x hx hhit
    obtain ⟨s0, hs0, rfl⟩ := hs
    rw [scale4Midpoint_reflect, ← reflectPoint_reflectPoint i x, onOpenRay_reflect] at hx
    apply h s0 hs0 (reflectPoint i x) hx
    unfold SegmentHits at hhit ⊢
    rw [← onSegment_reflect i, reflectPoint_reflectPoint, ← scale4Position_reflect,
      ← scale4Position_reflect]
    exact hhit
  constructor
  · intro h
    have h' := key _ _ _ _ h
    rwa [Set.image_image, reflectDirection_reflectDirection, reflectPosition_reflectPosition,
      reflectPosition_reflectPosition, show (fun s => reflectSegment i (reflectSegment i s)) = id
        from funext (reflectSegment_reflectSegment i), Set.image_id] at h'
  · exact key O e p q

/-- Reflection of a lattice path (VIS4: simplicity and incidence are transported). -/
def LatticePath.reflect (i : Fin 2) (P : LatticePath 2) : LatticePath 2 :=
  P.map (reflectPosition i) (reflectPosition_injective i) (fun _ _ h => adjacent_reflect i h)

/-- The obstacles of the reflected path are the reflected obstacles. -/
theorem obstacles_reflect (i : Fin 2) (P : LatticePath 2) :
    pathObstacles (LatticePath.reflect i P) = reflectSegment i '' pathObstacles P := by
  ext s
  simp only [pathObstacles, LatticePath.reflect, LatticePath.bonds_map, Set.mem_setOf_eq,
    List.mem_map, Set.mem_image]
  rfl







/-- `x ↦ -x` swaps east and west (the east/west sign of a horizontal bond). -/
theorem reflectDirection_zero_east : reflectDirection 0 east = west ∧
    reflectDirection 0 west = east ∧ reflectDirection 0 north = north ∧
    reflectDirection 0 south = south := by decide





/-! ### Non-vacuity -/







end Planar
end Geometry
end Tile

end

/- Original source header (imports hoisted; attribution retained):
import Tile.Geometry.Planar.Visibility
-/
/- Source Tile.Geometry.Planar.Polygon; source SHA256 871b0ceaca297615c62d55a9ef6847b71501b59475133bde442287633a20ac63 -/
section
set_option autoImplicit false


/-!
# The canonical pump polygon (GEO5)

Plan §7.2 row `Geometry/Planar/Polygon` (global-prefix-minimum polygon; VIS3′ polygon, wall
at min x of `P[0..j]`; D14 closed 3–0) and §7.10 row `Geometry/Planar/Polygon`
(declaration `canonicalPump_polygon` [GEO5]; contract: *positional pump equations as data;
global prefix minimum, low baseline; typed adapter downstream*).  Paper proof: D r04 C.1
(lines 240–276: the geometric transfer lemma and its finite polygon), checked by P r05 D1 and
F r05 D1; frozen binders and conclusions D r08 C4 `canonicalPump_polygon`; round-9/10
qualifications (positional input, no Geometry → ATAM → Geometry cycle; minimum over all of
`P[0..j]`; explicit low baseline).

Data (`PumpPolygonData`): a finite simple position path `P`; `i < j < |P| − 1` with east
bonds `g_i`, `g_j`, `g_j` south-visible in the whole of `P`; `Δ = P_j − P_i`, `Δ_x > 0`; a
sequence `q` with the positional pump equations (`q_v = P_v`, `v ≤ j`;
`q_(v+d) = q_v + Δ`, `v ≥ i`) and `q[0..K]` simple, `K ≥ j + 1`; an index `a ≤ j` attaining
`x_min = min x(P[0..j])`; a baseline `Y` at least two below every vertex of `q[0..K]`.
`LatticePath.pumpPos` produces the pump equations for any `P` (`pumpPos_prefix`,
`pumpPos_period`); `exists_globalMin`, `exists_baseline` produce `a` and `Y`.

The polygon Γ (`PumpPolygonData.polygon`) on the common 4× microgrid
(`Geometry/Planar/Lattice`), with `A = (x_min − 2, y(P_a))`, `B = (x(m_j), Y)`:
`A → P_a`; the original arc `P[a..j]`; the half-edge `P_j → m_j`; the right wall `m_j → B`
(the downward `g_j`-ray); the bottom `B → (x_min − 2, Y)`; the left wall back to `A`.
"Inside" is the GEO1 dual-cell parity (`Geometry/Planar/CycleParity`); no Jordan or
two-component theorem is used or asserted.  The west case (`canonicalPump_polygon_west`) is
the VIS4 reflection `x ↦ -x` of the whole data (`LatticePath.reflect`, `visible_signTransport`)
followed by the east theorem; parity is transported off Γ (`ClosedWalk.vertexParity_reflectX`).

## Exported declarations (plan §7.10 row `Geometry/Planar/Polygon`, node GEO5)

* `Tile.Geometry.Planar.canonicalPump_polygon` — **GEO5**, bundled conclusions (i)–(vi).
* `Tile.Geometry.Planar.PumpPolygonData` — the GEO5 binders (positional pump data).
* `Tile.Geometry.Planar.PumpPolygonData.polygon`, `.vertex`, `.f1`–`.f6`, `.L4`, `.L5`,
  `.L6`, `.S1`–`.S6`, `.xm`, `.ya`, `.xj`, `.yj` — the six-piece cycle (GEO5 construction).
* `.polygon_isSimple` — GEO5 (i), with `.vertex_f1`–`.vertex_f6`, `.f1_step`–`.f6_step`,
  `.step`, `.closed`, `.vertex_cases`, `.visits_cases`, `.f2_eq`, `.f2_zero`, `.f2_end`,
  `.f3_eq`, `.f2_bounds`, `.f2_ne_f3`, `.f2_ne_f4`, `.f2_inj`, `.bond_eq_of_visible`,
  `.facts`, `.xm_le`, `.a_lt`, `.ylow_P`, `.adjP`, `.injP`.
* `.ray_not_visits`, `.ray_parity`, `.onOpenRay_south` — GEO5 (ii), protected rays parity one,
  with `.visits_y`, `.exists_lowBox`, `.parity_below`.
* `.q_succ_j`, `.qj1_not_visits`, `.qj1_parity`, `.col3_not_visits` — GEO5 (iii), the first
  pumped tile `q_(j+1) = P_(j+1)` has parity zero (3/4-offset escape column).
* `.tail_form`, `.tail_x`, `.q_adj`, `.tail_ne` — GEO5 (iv), suffix vertices `P_s + rΔ`.
* `.tailPt`, `.tail_unitStep`, `.tailPt_zero`, `.tailPt_mid`, `.tail_meets` — GEO5 (v), the
  suffix walk meets Γ only on the open right wall.
* `.tail_parity_zero`, `.first_entry`, `.first_crossing` — GEO5 (vi), the first entry is
  through the downward `g_j`-ray (consumer form for a hiding suffix bond).
* `Tile.Geometry.Planar.exists_globalMin`, `Tile.Geometry.Planar.exists_baseline` — the
  canonical choices of `a` and `Y`.
* `Tile.Geometry.LatticePath.vertexAt` (`vertexAt_eq`, `adjacent_vertexAt`, `vertexAt_inj`,
  `bond_vertexAt`), `Tile.Geometry.LatticePath.pumpPos`, `pumpPos_prefix`, `pumpPos_period` —
  vertex access and the positional pump (PUMP1/PUMP2 positions, input producer).
* `Tile.Geometry.Planar.segPt`, `adjacent_coords`, `segPt_cases`, `segPt_zero`, `segPt_four`,
  `segPt_unitStep`, `segPt_offcol`, `segPt_tile`, `segPt_meet`, `segPt_index_inj`,
  `Tile.Geometry.Planar.walkPt`, `walkPt_unitStep`, `walkPt_of_mod` — microgrid points of
  tile bonds and walks (incidence adapters).
* `Tile.Geometry.Planar.canonicalPump_polygon_west` — **GEO5, west case** (mirrored
  conclusions), with `Tile.Geometry.Planar.PumpPolygonDataWest` (west binders: `g_i`, `g_j`
  west, `Δ_x < 0`, global prefix maximum), `.toEast` (VIS4 reflection `x ↦ -x` of the whole
  data, via `visible_south_reflect` = `visible_signTransport` + `obstacles_reflect`),
  `.polygon` (reflection of the east polygon), `.tailPt`, `.toEast_tailPt`, `.visits_iff`,
  `.vertexParity_eq`; the walk reflection `Tile.Geometry.Planar.ClosedWalk.reflectX`
  (`visits_reflectX`, `isSimple_reflectX`, `crossingCount_reflectX`, `vertexParity_reflectX`)
  and the adapters `reflectPoint_zero`, `reflectPosition_zero_fst`, `reflectPosition_zero_snd`,
  `reflectPosition_sub`, `reflectPosition_nsmul`,
  `vertexAt_reflect`, `length_reflect`, `segPt_reflect`, `unitStep_reflect`.  No turn datum
  enters GEO5, so `signTransport_turn` is not needed here.
* Non-vacuity (`Tile.Geometry.Planar.PolygonExample`): `exPath`, `exPath_v0`–`exPath_v2`,
  `exPump_eq`, `exData` (pump sequence produced by `pumpPos`), `example_polygon`; west:
  `exPathW`, `exPumpW_eq`, `exDataW`, `example_polygon_west`.
-/

namespace Tile
namespace Geometry

/-! ### Vertex access and the positional pump -/

namespace LatticePath

variable {d : ℕ} (P : LatticePath d)







theorem vertexAt_inj {s t : ℕ} (hs : s < P.vertices.length) (ht : t < P.vertices.length)
    (h : P.vertexAt s = P.vertexAt t) : s = t := by
  rw [P.vertexAt_eq hs, P.vertexAt_eq ht] at h
  exact (P.nodup.getElem_inj_iff).mp h

theorem bond_vertexAt {s : ℕ} (hs : s + 1 < P.vertices.length) :
    (P.vertexAt s, P.vertexAt (s + 1)) ∈ P.bonds :=
  P.mem_bonds_iff.mpr ⟨s, hs, by rw [P.vertexAt_eq (by omega), P.vertexAt_eq hs]⟩







end LatticePath

namespace Planar

/-! ### Microgrid points of a tile bond -/













/-- A microgrid point of a bond in a non-tile column `4c + m` (`0 < m < 4`): the bond is
horizontal in tile column `c`, and the point is on its row. -/
theorem segPt_offcol {A B : Position 2} (h : Adjacent A B) {k : ℕ} (hk : k < 4) {c m y : ℤ}
    (hm0 : 0 < m) (hm4 : m < 4) (e : segPt A B k = (4 * c + m, y)) :
    HorizontalAt (A, B) c (A 1) ∧ y = 4 * A 1 := by
  rcases segPt_cases h with ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ <;>
    rw [e'] at e <;> simp only [Prod.mk.injEq] at e <;> refine ⟨?_, by omega⟩ <;>
    dsimp only [HorizontalAt] <;> omega

/-- A microgrid tile point `(4c, 4r)` on a bond `A → B` at an index `k < 4` is `4A`. -/
theorem segPt_tile {A B : Position 2} (h : Adjacent A B) {k : ℕ} (hk : k < 4) {c r : ℤ}
    (e : segPt A B k = (4 * c, 4 * r)) : k = 0 ∧ A 0 = c ∧ A 1 = r := by
  rcases segPt_cases h with ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ <;>
    rw [e'] at e <;> simp only [Prod.mk.injEq] at e <;> omega

/-- **Two bonds meet only at a shared endpoint or along the same bond**: a common microgrid
point at indices `k, l < 4` forces the start `A` of the first bond to be an endpoint of the
second. -/
theorem segPt_meet {A B C D : Position 2} (hAB : Adjacent A B) (hCD : Adjacent C D)
    {k l : ℕ} (hk : k < 4) (hl : l < 4) (e : segPt A B k = segPt C D l) : A = C ∨ A = D := by
  have key : (A 0 = C 0 ∧ A 1 = C 1) ∨ (A 0 = D 0 ∧ A 1 = D 1) := by
    rcases segPt_cases hAB with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;>
      rcases segPt_cases hCD with ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ <;>
      rw [ea, ec] at e <;> simp only [Prod.mk.injEq] at e <;> omega
  rcases key with ⟨x0, x1⟩ | ⟨x0, x1⟩
  · exact Or.inl (position2_ext x0 x1)
  · exact Or.inr (position2_ext x0 x1)

/-- Points of one bond are distinct. -/
theorem segPt_index_inj {A B : Position 2} (h : Adjacent A B) {k l : ℕ}
    (e : segPt A B k = segPt A B l) : k = l := by
  rcases segPt_cases h with ⟨-, -, ea⟩ | ⟨-, -, ea⟩ | ⟨-, -, ea⟩ | ⟨-, -, ea⟩ <;>
    rw [ea, ea] at e <;> simp only [Prod.mk.injEq] at e <;> omega

/-! ### Microgrid walks along a position sequence -/








/-! ### The canonical pump data (positional pump equations as data) -/



namespace PumpPolygonData

variable (D : PumpPolygonData)














theorem injP {s t : ℕ} (hs : s ≤ D.j + 1) (ht : t ≤ D.j + 1)
    (h : D.P.vertexAt s = D.P.vertexAt t) : s = t :=
  D.P.vertexAt_inj (by have := D.hj; omega) (by have := D.hj; omega) h














/-! The six pieces (D r04 C.1; D r08 C4), each listed from its first point, on the 4×
microgrid: `A → P_a`, the original arc `P[a..j]`, the half-edge `P_j → m_j`, the right wall
`m_j → B` down the downward `g_j`-ray, the bottom `B → (x_min − 2, Y)`, the left wall
`(x_min − 2, Y) → A`, with `A = (x_min − 2, y(P_a))`, `B = (x(m_j), Y)`. -/










theorem f2_eq (n : ℕ) :
    D.f2 n = segPt (D.P.vertexAt (D.a + n / 4)) (D.P.vertexAt (D.a + n / 4 + 1)) (n % 4) := rfl





theorem f3_eq (n : ℕ) : D.f3 n = segPt (D.P.vertexAt D.j) (D.P.vertexAt (D.j + 1)) n := by
  simp [f3, segPt, D.east_j.1, D.east_j.2, xj, yj]


























/-- Every cycle vertex before the end lies on one piece, at a known index. -/
theorem vertex_cases {N : ℕ} (hN : N < D.S6) :
    (N < D.S1 ∧ D.vertex N = D.f1 N) ∨
      (D.S1 ≤ N ∧ N < D.S2 ∧ D.vertex N = D.f2 (N - D.S1)) ∨
      (D.S2 ≤ N ∧ N < D.S3 ∧ D.vertex N = D.f3 (N - D.S2)) ∨
      (D.S3 ≤ N ∧ N < D.S4 ∧ D.vertex N = D.f4 (N - D.S3)) ∨
      (D.S4 ≤ N ∧ N < D.S5 ∧ D.vertex N = D.f5 (N - D.S4)) ∨
      (D.S5 ≤ N ∧ N < D.S6 ∧ D.vertex N = D.f6 (N - D.S5)) := by
  by_cases c1 : N < D.S1
  · exact Or.inl ⟨c1, D.vertex_f1 (by omega)⟩
  by_cases c2 : N < D.S2
  · exact Or.inr (Or.inl ⟨by omega, c2, D.vertex_f2 (by omega) (by omega)⟩)
  by_cases c3 : N < D.S3
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, c3, D.vertex_f3 (by omega) (by omega)⟩))
  by_cases c4 : N < D.S4
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, c4, D.vertex_f4 (by omega) (by omega)⟩)))
  by_cases c5 : N < D.S5
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, c5,
      D.vertex_f5 (by omega) (by omega)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hN, D.vertex_f6 (by omega)⟩))))

/-- The points of Γ, piece by piece. -/
theorem visits_cases {p : Point} (hp : D.polygon.Visits p) :
    (∃ n < 8, p = D.f1 n) ∨ (∃ n < 4 * (D.j - D.a), p = D.f2 n) ∨ (∃ n < 2, p = D.f3 n) ∨
      (∃ n < D.L4, p = D.f4 n) ∨ (∃ n < D.L5, p = D.f5 n) ∨ (∃ n ≤ D.L6, p = D.f6 n) := by
  obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6, -⟩ := D.facts
  obtain ⟨N, hN, rfl⟩ := hp
  change N ≤ D.S6 at hN
  rw [show D.polygon.vertex N = D.vertex N from rfl]
  rcases Nat.lt_or_ge N D.S6 with hlt | hge
  · rcases D.vertex_cases hlt with ⟨c, e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ |
        ⟨c, c', e⟩ <;> rw [e]
    · exact Or.inl ⟨N, by omega, rfl⟩
    · exact Or.inr (Or.inl ⟨_, by omega, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, by omega, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by omega, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by omega, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, by omega, rfl⟩))))
  · rw [D.vertex_f6 (by omega)]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, by omega, rfl⟩))))

/-! #### Piece 2 against the others -/

theorem f2_bounds {n : ℕ} (hn : n < 4 * (D.j - D.a)) :
    4 * D.xm ≤ (D.f2 n).1 ∧ 4 * D.Y + 8 ≤ (D.f2 n).2 := by
  have hs : D.a + n / 4 < D.j := by omega
  have b1 := D.xm_le hs.le
  have b2 := D.xm_le (show D.a + n / 4 + 1 ≤ D.j by omega)
  have b3 := D.ylow_P hs.le
  have b4 := D.ylow_P (show D.a + n / 4 + 1 ≤ D.j by omega)
  have hk : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [f2_eq]
  rcases segPt_cases (D.adjP hs.le) with ⟨h0, h1, e⟩ | ⟨h0, h1, e⟩ | ⟨h0, h1, e⟩ | ⟨h0, h1, e⟩ <;>
    rw [e] <;> dsimp only <;> omega

theorem f2_ne_f3 {n m : ℕ} (hn : n < 4 * (D.j - D.a)) (hm : m < 2) : D.f2 n ≠ D.f3 m := by
  intro h
  have hs : D.a + n / 4 < D.j := by omega
  rw [f2_eq, f3_eq] at h
  rcases segPt_meet (D.adjP hs.le) (D.adjP le_rfl) (Nat.mod_lt _ (by norm_num)) (by omega) h
    with h' | h'
  · have := D.injP (by omega) (by omega) h'; omega
  · have := D.injP (by omega) (by omega) h'; omega

/-- A bond of `P` horizontal in the column of the visible bond `g_t`, at a row not above
`g_t`, is `g_t` itself. -/
theorem bond_eq_of_visible {t s : ℕ} (ht : t + 1 < D.P.vertices.length)
    (hs : s + 1 < D.P.vertices.length)
    (heast : (D.P.vertexAt (t + 1)) 0 = (D.P.vertexAt t) 0 + 1 ∧
      (D.P.vertexAt (t + 1)) 1 = (D.P.vertexAt t) 1)
    (hvis : VisibleFrom (pathObstacles D.P) south (D.P.vertexAt t) (D.P.vertexAt (t + 1)))
    {r : ℤ} (hh : HorizontalAt (D.P.vertexAt s, D.P.vertexAt (s + 1)) ((D.P.vertexAt t) 0) r)
    (hr : r ≤ (D.P.vertexAt t) 1) : s = t := by
  have hht : HorizontalAt (D.P.vertexAt t, D.P.vertexAt (t + 1)) ((D.P.vertexAt t) 0)
      ((D.P.vertexAt t) 1) := ⟨rfl, heast.2, Or.inl ⟨rfl, heast.1⟩⟩
  have hv := (visible_openRay D.P (D.P.bond_vertexAt ht) hht).mp hvis _
    (D.P.bond_vertexAt hs) r hh
  by_cases he : (D.P.vertexAt s, D.P.vertexAt (s + 1)) = (D.P.vertexAt t, D.P.vertexAt (t + 1))
  · exact D.P.vertexAt_inj (by omega) (by omega) (Prod.mk.inj he).1
  · have := hv he; omega

theorem f2_ne_f4 {n m : ℕ} (hn : n < 4 * (D.j - D.a)) (hm : m < D.L4) : D.f2 n ≠ D.f4 m := by
  intro h
  have hs : D.a + n / 4 < D.j := by omega
  rw [f2_eq, f4] at h
  obtain ⟨hh, hy⟩ := segPt_offcol (D.adjP hs.le) (Nat.mod_lt _ (by norm_num)) (c := D.xj)
    (m := 2) (by norm_num) (by norm_num) h
  have := D.bond_eq_of_visible D.hj (by have := D.hj; omega) D.east_j D.vis_j hh
    (by unfold yj at hy; omega)
  omega

theorem f2_inj {n n' : ℕ} (hn : n < 4 * (D.j - D.a)) (hn' : n' < 4 * (D.j - D.a))
    (h : D.f2 n = D.f2 n') : n = n' := by
  have hs : D.a + n / 4 < D.j := by omega
  have hs' : D.a + n' / 4 < D.j := by omega
  rw [f2_eq, f2_eq] at h
  have m1 := segPt_meet (D.adjP hs.le) (D.adjP hs'.le) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)) h
  have m2 := segPt_meet (D.adjP hs'.le) (D.adjP hs.le) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)) h.symm
  rcases m1 with e | e
  · have he := D.injP (by omega) (by omega) e
    rw [show D.a + n / 4 = D.a + n' / 4 by omega] at h
    have := segPt_index_inj (D.adjP hs'.le) h
    omega
  · have he := D.injP (by omega) (by omega) e
    rcases m2 with e' | e'
    · have := D.injP (by omega) (by omega) e'; omega
    · have := D.injP (by omega) (by omega) e'; omega

/-- **GEO5 (i): Γ is a nondegenerate simple cycle.** -/
theorem polygon_isSimple : D.polygon.IsSimple := by
  obtain ⟨hL4, hL5, hL6, h1, h2, h3, h4, h5, h6, ha, hx, hya, hyj⟩ := D.facts
  refine ⟨by change 3 ≤ D.S6; omega, ?_⟩
  intro N hN N' hN' h
  change N < D.S6 at hN
  change N' < D.S6 at hN'
  change D.vertex N = D.vertex N' at h
  have b2 : ∀ n, n < 4 * (D.j - D.a) → 4 * D.xm ≤ (D.f2 n).1 ∧ 4 * D.Y + 8 ≤ (D.f2 n).2 :=
    fun n hn => D.f2_bounds hn
  rcases D.vertex_cases hN with ⟨c, e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ |
      ⟨c, c', e⟩ <;>
    rcases D.vertex_cases hN' with ⟨d, e'⟩ | ⟨d, d', e'⟩ | ⟨d, d', e'⟩ | ⟨d, d', e'⟩ |
      ⟨d, d', e'⟩ | ⟨d, d', e'⟩ <;>
    rw [e, e'] at h
  all_goals first
    | (simp only [f1, f3, f4, f5, f6, Prod.mk.injEq] at h; omega)
    | (have := D.f2_inj (by omega) (by omega) h; omega)
    | exact absurd h (D.f2_ne_f3 (by omega) (by omega))
    | exact absurd h.symm (D.f2_ne_f3 (by omega) (by omega))
    | exact absurd h (D.f2_ne_f4 (by omega) (by omega))
    | exact absurd h.symm (D.f2_ne_f4 (by omega) (by omega))
    | (have hb := b2 _ (show N - D.S1 < 4 * (D.j - D.a) by omega)
       rw [h] at hb; simp only [f1, f5, f6] at hb; omega)
    | (have hb := b2 _ (show N' - D.S1 < 4 * (D.j - D.a) by omega)
       rw [← h] at hb; simp only [f1, f5, f6] at hb; omega)


/-! #### A low box and exterior parity -/

theorem visits_y {p : Point} (hp : D.polygon.Visits p) : 4 * D.Y ≤ p.2 := by
  obtain ⟨hL4, hL5, hL6, -, -, -, -, -, -, ha, hx, hya, hyj⟩ := D.facts
  rcases D.visits_cases hp with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ |
      ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
  · simp only [f1]; omega
  · have := D.f2_bounds hn; omega
  · simp only [f3]; omega
  · simp only [f4]; omega
  · simp only [f5]; omega
  · simp only [f6]; omega

/-- Γ lies in a box whose bottom is the baseline `4Y`. -/
theorem exists_lowBox : ∃ b : Box, D.polygon.InBox b ∧ b.ymin = 4 * D.Y := by
  obtain ⟨b, hb⟩ := D.polygon.exists_box
  refine ⟨⟨b.xmin, b.xmax, 4 * D.Y, b.ymax⟩, fun i hi => ?_, rfl⟩
  have h1 := hb i hi
  have h2 := D.visits_y ⟨i, hi, rfl⟩
  unfold Box.Contains at *
  exact ⟨h1.1, h1.2.1, h2, h1.2.2.2⟩

theorem parity_below {c : Cell} (hc : c.2 < 4 * D.Y) : D.polygon.parity c = 0 := by
  obtain ⟨b, hb, hy⟩ := D.exists_lowBox
  exact D.polygon.parity_eq_zero_of_cellOutside hb (Or.inr (Or.inr (Or.inl (by rw [hy]; exact hc))))

/-! #### Protected rays have parity one -/

/-- A point of the open downward ray of a protected `g_t`, above the baseline, is off Γ. -/
theorem ray_not_visits {t : ℕ} (ht : t < D.j)
    (heast : (D.P.vertexAt (t + 1)) 0 = (D.P.vertexAt t) 0 + 1 ∧
      (D.P.vertexAt (t + 1)) 1 = (D.P.vertexAt t) 1)
    (hvis : VisibleFrom (pathObstacles D.P) south (D.P.vertexAt t) (D.P.vertexAt (t + 1)))
    (hxt : (D.P.vertexAt t) 0 < D.xj) {h : ℤ} (h1 : 4 * D.Y < h)
    (h2 : h < 4 * (D.P.vertexAt t) 1) :
    ¬D.polygon.Visits (4 * (D.P.vertexAt t) 0 + 2, h) := by
  obtain ⟨hL4, hL5, hL6, -, -, -, -, -, -, ha, hx, hya, hyj⟩ := D.facts
  have hxt' := D.xm_le ht.le
  intro hv
  rcases D.visits_cases hv with ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ |
      ⟨n, hn, e⟩ | ⟨n, hn, e⟩
  · simp only [f1, Prod.mk.injEq] at e; omega
  · have hs : D.a + n / 4 < D.j := by omega
    rw [f2_eq] at e
    obtain ⟨hh, hy⟩ := segPt_offcol (D.adjP hs.le) (Nat.mod_lt _ (by norm_num))
      (c := (D.P.vertexAt t) 0) (m := 2) (by norm_num) (by norm_num) e.symm
    have := D.bond_eq_of_visible (by have := D.hj; omega) (by have := D.hj; omega) heast hvis hh
      (by omega)
    subst this
    omega
  · simp only [f3, Prod.mk.injEq] at e; omega
  · simp only [f4, Prod.mk.injEq] at e; omega
  · simp only [f5, Prod.mk.injEq] at e; omega
  · simp only [f6, Prod.mk.injEq] at e; omega

/-- **GEO5 (ii): protected rays have parity one.** -/
theorem ray_parity {t : ℕ} (ht : t < D.j)
    (heast : (D.P.vertexAt (t + 1)) 0 = (D.P.vertexAt t) 0 + 1 ∧
      (D.P.vertexAt (t + 1)) 1 = (D.P.vertexAt t) 1)
    (hvis : VisibleFrom (pathObstacles D.P) south (D.P.vertexAt t) (D.P.vertexAt (t + 1)))
    (hxt : (D.P.vertexAt t) 0 < D.xj) {h : ℤ} (h1 : 4 * D.Y < h)
    (h2 : h < 4 * (D.P.vertexAt t) 1) :
    D.polygon.vertexParity (4 * (D.P.vertexAt t) 0 + 2, h) = 1 := by
  obtain ⟨hL4, hL5, hL6, -, -, -, h4, h5, -, ha, hx, hya, hyj⟩ := D.facts
  have hxt' := D.xm_le ht.le
  set xt := (D.P.vertexAt t) 0 with hxtdef
  -- the bottom edge in column `4xt + 2` is on Γ (piece 5)
  have hbot : D.polygon.parity (4 * xt + 2, 4 * D.Y) = 1 := by
    have hn := D.polygon.parity_north (4 * xt + 2, 4 * D.Y - 1)
    simp only [Cell.north, Cell.northEdge, sub_add_cancel] at hn
    rw [hn, D.parity_below (by simp), zero_add,
      D.polygon.cast_multiplicity_eq_one_iff D.polygon_isSimple]
    set n : ℕ := (4 * (D.xj - xt) - 1).toNat with hn'
    have hncast : (n : ℤ) = 4 * (D.xj - xt) - 1 := Int.toNat_of_nonneg (by omega)
    refine ⟨D.S4 + n, by change D.S4 + n < D.S6; have := D.facts.2.2.2.2.2.2.2.2.1; omega, ?_⟩
    change UnitEdge.Traverses _ (D.vertex (D.S4 + n)) (D.vertex (D.S4 + n + 1))
    rw [D.vertex_f5 (by omega) (by omega), D.vertex_f5 (by omega) (by omega),
      show D.S4 + n - D.S4 = n by omega, show D.S4 + n + 1 - D.S4 = n + 1 by omega]
    right
    simp only [UnitEdge.tip, UnitEdge.base, f5, Prod.mk.injEq, and_true]
    omega
  have key : ∀ k : ℕ, 4 * D.Y + k < 4 * (D.P.vertexAt t) 1 →
      D.polygon.parity (4 * xt + 2, 4 * D.Y + k) = 1 := by
    intro k
    induction k with
    | zero => intro _; simpa using hbot
    | succ k ih =>
      intro hk
      have hnv := D.ray_not_visits ht heast hvis hxt (h := 4 * D.Y + k + 1) (by omega) (by omega)
      have := D.polygon.parity_north_of_not_visits (4 * xt + 2) (4 * D.Y + k) (Or.inl hnv)
      rw [show 4 * D.Y + ((k + 1 : ℕ) : ℤ) = 4 * D.Y + k + 1 by push_cast; ring, this]
      exact ih (by omega)
  have := key (h - 4 * D.Y).toNat (by rw [Int.toNat_of_nonneg (by omega)]; omega)
  rwa [Int.toNat_of_nonneg (by omega), show 4 * D.Y + (h - 4 * D.Y) = h by ring] at this

/-! #### The first pumped tile has parity zero -/

theorem q_succ_j : D.q (D.j + 1) = D.P.vertexAt (D.j + 1) := by
  have h := D.q_period (D.i + 1) (by omega)
  rw [show D.i + 1 + (D.j - D.i) = D.j + 1 by have := D.hij; omega,
    D.q_prefix (D.i + 1) (by have := D.hij; omega)] at h
  rw [h]
  have e1 := D.east_i
  have e2 := D.east_j
  apply position2_ext
  · simp [Position.translate]; omega
  · simp [Position.translate]; omega

theorem col3_not_visits {h : ℤ} (h2 : h ≤ 4 * D.yj) :
    ¬D.polygon.Visits (4 * D.xj + 3, h) := by
  obtain ⟨hL4, hL5, hL6, -, -, -, -, -, -, ha, hx, hya, hyj⟩ := D.facts
  intro hv
  rcases D.visits_cases hv with ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ |
      ⟨n, hn, e⟩ | ⟨n, hn, e⟩
  · simp only [f1, Prod.mk.injEq] at e; omega
  · have hs : D.a + n / 4 < D.j := by omega
    rw [f2_eq] at e
    obtain ⟨hh, hy⟩ := segPt_offcol (D.adjP hs.le) (Nat.mod_lt _ (by norm_num))
      (c := D.xj) (m := 3) (by norm_num) (by norm_num) e.symm
    have := D.bond_eq_of_visible D.hj (by have := D.hj; omega) D.east_j D.vis_j hh
      (by unfold yj at h2; omega)
    omega
  · simp only [f3, Prod.mk.injEq] at e; omega
  · simp only [f4, Prod.mk.injEq] at e; omega
  · simp only [f5, Prod.mk.injEq] at e; omega
  · simp only [f6, Prod.mk.injEq] at e; omega

theorem qj1_not_visits : ¬D.polygon.Visits (scale4Position (D.q (D.j + 1))) := by
  obtain ⟨hL4, hL5, hL6, -, -, -, -, -, -, ha, hx, hya, hyj⟩ := D.facts
  have e2 := D.east_j
  rw [D.q_succ_j]
  intro hv
  rcases D.visits_cases hv with ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ |
      ⟨n, hn, e⟩ | ⟨n, hn, e⟩
  · simp only [f1, scale4Position, Prod.mk.injEq] at e; unfold xj at *; omega
  · have hs : D.a + n / 4 < D.j := by omega
    rw [f2_eq] at e
    obtain ⟨-, h0, h1⟩ := segPt_tile (D.adjP hs.le) (Nat.mod_lt _ (by norm_num)) e.symm
    have := D.injP (by omega) le_rfl (position2_ext h0 h1)
    omega
  · simp only [f3, scale4Position, Prod.mk.injEq] at e; unfold xj at *; omega
  · simp only [f4, scale4Position, Prod.mk.injEq] at e; unfold xj at *; omega
  · simp only [f5, scale4Position, Prod.mk.injEq] at e; unfold xj at *; omega
  · simp only [f6, scale4Position, Prod.mk.injEq] at e; unfold xj at *; omega

/-- **GEO5 (iii): the first pumped tile `q_(j+1) = P_j + (1, 0) = P_(j+1)` is off Γ and has
parity zero**, by the explicit escape route down the column `x = 4 x(P_j) + 3`. -/
theorem qj1_parity : D.polygon.vertexParity (scale4Position (D.q (D.j + 1))) = 0 := by
  have hyj := D.facts.2.2.2.2.2.2.2.2.2.2.2.2
  have hcol : ∀ k : ℕ, 4 * D.Y - 1 + k ≤ 4 * D.yj →
      D.polygon.vertexParity (4 * D.xj + 3, 4 * D.Y - 1 + k) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa [ClosedWalk.vertexParity] using D.parity_below (c := (4 * D.xj + 3, 4 * D.Y - 1))
        (by simp)
    | succ k ih =>
      intro hk
      rw [← ih (by omega)]
      symm
      apply D.polygon.vertexParity_eq_of_unitStep
      · dsimp only [UnitStep]; omega
      · exact D.col3_not_visits (by omega)
      · exact D.col3_not_visits (by push_cast; omega)
  have htop := hcol (4 * D.yj - (4 * D.Y - 1)).toNat (by rw [Int.toNat_of_nonneg (by omega)]; omega)
  rw [Int.toNat_of_nonneg (by omega), show 4 * D.Y - 1 + (4 * D.yj - (4 * D.Y - 1)) = 4 * D.yj by
    ring] at htop
  rw [← htop]
  symm
  apply D.polygon.vertexParity_eq_of_unitStep
  · rw [D.q_succ_j]
    have e1 := D.east_j
    dsimp only [UnitStep, scale4Position]
    unfold xj yj
    omega
  · exact D.col3_not_visits le_rfl
  · exact D.qj1_not_visits

/-! #### The canonical suffix -/

/-- `q` is a lattice walk: consecutive positions are grid-adjacent. -/
theorem q_adj (v : ℕ) : Adjacent (D.q v) (D.q (v + 1)) := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    by_cases hv : v < D.j
    · rw [D.q_prefix v hv.le, D.q_prefix (v + 1) hv]
      exact D.adjP hv.le
    · have hw : D.i ≤ v - (D.j - D.i) := by have := D.hij; omega
      rw [show v = v - (D.j - D.i) + (D.j - D.i) by have := D.hij; omega,
        show v - (D.j - D.i) + (D.j - D.i) + 1 = v - (D.j - D.i) + 1 + (D.j - D.i) by omega,
        D.q_period _ hw, D.q_period _ (by omega)]
      exact (ih _ (by have := D.hij; omega)).translate _

/-- **GEO5 (iv): tail form.**  Every suffix vertex `q_v`, `v ≥ j + 1`, is `P_s + rΔ` with
`i + 1 ≤ s ≤ j` and `r ≥ 1`. -/
theorem tail_form (v : ℕ) (hv : D.j + 1 ≤ v) :
    ∃ s r : ℕ, D.i + 1 ≤ s ∧ s ≤ D.j ∧ 1 ≤ r ∧
      D.q v = Position.translate (r • (D.P.vertexAt D.j - D.P.vertexAt D.i)) (D.P.vertexAt s) := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    have hd := D.hij
    have hw : D.i ≤ v - (D.j - D.i) := by omega
    have hqv : D.q v = Position.translate (D.P.vertexAt D.j - D.P.vertexAt D.i)
        (D.q (v - (D.j - D.i))) := by
      rw [← D.q_period _ hw, show v - (D.j - D.i) + (D.j - D.i) = v by omega]
    by_cases hsmall : v - (D.j - D.i) ≤ D.j
    · refine ⟨v - (D.j - D.i), 1, by omega, hsmall, le_rfl, ?_⟩
      rw [hqv, D.q_prefix _ hsmall, one_nsmul]
    · obtain ⟨s, r, h1, h2, h3, h4⟩ := ih (v - (D.j - D.i)) (by omega) (by omega)
      refine ⟨s, r + 1, h1, h2, by omega, ?_⟩
      rw [hqv, h4, succ_nsmul]
      simp only [Position.translate]
      ac_rfl

theorem tail_x {v : ℕ} (hv : D.j + 1 ≤ v) : D.xm + 1 ≤ (D.q v) 0 := by
  obtain ⟨s, r, h1, h2, h3, h4⟩ := D.tail_form v hv
  have hs := D.xm_le h2
  have hd := D.dx_pos
  have hr : (1 : ℤ) ≤ (r : ℤ) * ((D.P.vertexAt D.j) 0 - (D.P.vertexAt D.i) 0) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast h3) (by omega)
  rw [h4]
  have hcast : ((r : Fin 2 → ℤ) 0) = (r : ℤ) := rfl
  simp only [Position.translate, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, hcast]
  omega

theorem tail_ne {u w : ℕ} (hu : u ≤ D.j) (hw1 : D.j + 1 ≤ w) (hw2 : w ≤ D.K) :
    D.q w ≠ D.P.vertexAt u := fun h => by
  have := D.q_simple w hw2 u (by have := D.hK; omega) (h.trans (D.q_prefix u hu).symm)
  omega



theorem tail_unitStep (N : ℕ) : UnitStep (D.tailPt N) (D.tailPt (N + 1)) :=
  walkPt_unitStep (D.q_adj _)

/-- **GEO5 (v): the canonical suffix meets Γ only on the open right wall**, strictly below
`m_j` and above the baseline: the retained arc, the half-edge, the left connector and wall
and the bottom are all avoided. -/
theorem tail_meets {N : ℕ} (hN : N ≤ 4 * (D.K - (D.j + 1)))
    (hv : D.polygon.Visits (D.tailPt N)) :
    (D.tailPt N).1 = 4 * D.xj + 2 ∧ 4 * D.Y < (D.tailPt N).2 ∧ (D.tailPt N).2 < 4 * D.yj := by
  obtain ⟨hL4, hL5, hL6, -, -, -, -, -, -, ha, hx, hya, hyj⟩ := D.facts
  have hK := D.hK
  obtain ⟨v, hvdef⟩ : ∃ v, v = D.j + 1 + N / 4 := ⟨_, rfl⟩
  have hvK : v ≤ D.K := by omega
  have hxA := D.tail_x (v := v) (by omega)
  have hxB := D.tail_x (v := v + 1) (by omega)
  have hyA := D.Y_low v hvK
  have hT : D.tailPt N = segPt (D.q v) (D.q (v + 1)) (N % 4) := by rw [hvdef]; rfl
  have hk4 : N % 4 < 4 := Nat.mod_lt _ (by norm_num)
  by_cases hk : N % 4 = 0
  · -- a tile point `4 q_v`
    rw [hT, hk, segPt_zero] at hv ⊢
    exfalso
    rcases D.visits_cases hv with ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ |
        ⟨n, hn, e⟩ | ⟨n, hn, e⟩
    · simp only [f1, scale4Position, Prod.mk.injEq] at e; omega
    · have hs : D.a + n / 4 < D.j := by omega
      rw [f2_eq] at e
      obtain ⟨-, h0, h1⟩ := segPt_tile (D.adjP hs.le) (Nat.mod_lt _ (by norm_num)) e.symm
      exact D.tail_ne (u := D.a + n / 4) hs.le (by omega) hvK (position2_ext h0 h1).symm
    · simp only [f3, scale4Position, Prod.mk.injEq] at e
      have hm : n = 0 := by omega
      subst hm
      exact D.tail_ne le_rfl (by omega) hvK (position2_ext (by unfold xj at e; omega)
        (by unfold yj at e; omega))
    · simp only [f4, scale4Position, Prod.mk.injEq] at e; omega
    · simp only [f5, scale4Position, Prod.mk.injEq] at e; omega
    · simp only [f6, scale4Position, Prod.mk.injEq] at e; omega
  · have hvK1 : v + 1 ≤ D.K := by omega
    have hyB := D.Y_low (v + 1) hvK1
    rw [hT] at hv ⊢
    rcases D.visits_cases hv with ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | ⟨n, hn, e⟩ |
        ⟨n, hn, e⟩ | ⟨n, hn, e⟩
    · exfalso
      rcases segPt_cases (D.q_adj v) with ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ |
          ⟨h0, h1, e'⟩ <;> rw [e'] at e <;> (simp only [f1, Prod.mk.injEq] at e; try omega)
    · exfalso
      have hs : D.a + n / 4 < D.j := by omega
      rw [f2_eq] at e
      rcases segPt_meet (D.adjP hs.le) (D.q_adj v) (Nat.mod_lt _ (by norm_num)) hk4 e.symm
        with h' | h'
      · exact D.tail_ne hs.le (by omega) hvK h'.symm
      · exact D.tail_ne hs.le (by omega) hvK1 h'.symm
    · exfalso
      rw [f3_eq] at e
      rcases segPt_meet (D.adjP le_rfl) (D.q_adj v) (by omega) hk4 e.symm with h' | h'
      · exact D.tail_ne le_rfl (by omega) hvK h'.symm
      · exact D.tail_ne le_rfl (by omega) hvK1 h'.symm
    · by_cases hn0 : n = 0
      · exfalso
        subst hn0
        have em : D.f4 0 = segPt (D.P.vertexAt D.j) (D.P.vertexAt (D.j + 1)) 2 := by
          simp [f4, segPt, D.east_j.1, D.east_j.2, xj, yj]
        rw [em] at e
        rcases segPt_meet (D.adjP le_rfl) (D.q_adj v) (by norm_num) hk4 e.symm with h' | h'
        · exact D.tail_ne le_rfl (by omega) hvK h'.symm
        · exact D.tail_ne le_rfl (by omega) hvK1 h'.symm
      · rw [e]; simp only [f4, true_and]; omega
    · exfalso
      rcases segPt_cases (D.q_adj v) with ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ |
          ⟨h0, h1, e'⟩ <;> rw [e'] at e <;> (simp only [f5, Prod.mk.injEq] at e; try omega)
    · exfalso
      rcases segPt_cases (D.q_adj v) with ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ |
          ⟨h0, h1, e'⟩ <;> rw [e'] at e <;> (simp only [f6, Prod.mk.injEq] at e; try omega)

theorem tailPt_zero : D.tailPt 0 = scale4Position (D.q (D.j + 1)) := by
  rw [tailPt, walkPt_of_mod (by norm_num)]

/-- Off Γ, the parity is constant along the suffix walk. -/
theorem tail_parity_zero {M : ℕ} (hM : ∀ m ≤ M, ¬D.polygon.Visits (D.tailPt m)) :
    D.polygon.vertexParity (D.tailPt M) = 0 := by
  induction M with
  | zero => rw [D.tailPt_zero]; exact D.qj1_parity
  | succ M ih =>
    rw [← ih (fun m hm => hM m (by omega))]
    symm
    exact D.polygon.vertexParity_eq_of_unitStep (D.tail_unitStep M) (hM M (by omega))
      (hM (M + 1) le_rfl)

/-- **GEO5 (vi), general form: the first entry is through the downward `g_j`-ray.**  If the
suffix walk reaches an off-Γ point of parity one, then its first Γ-point is the midpoint of
a horizontal suffix bond in the column of `g_j`, strictly between the baseline and `g_j`,
and every earlier suffix point is off Γ with parity zero. -/
theorem first_entry {N : ℕ} (hN : N ≤ 4 * (D.K - (D.j + 1)))
    (hnv : ¬D.polygon.Visits (D.tailPt N)) (hpar : D.polygon.vertexParity (D.tailPt N) = 1) :
    ∃ b, D.j + 1 ≤ b ∧ b + 1 ≤ D.K ∧ 4 * (b - (D.j + 1)) + 2 < N ∧
      HorizontalAt (D.q b, D.q (b + 1)) D.xj ((D.q b) 1) ∧ D.Y < (D.q b) 1 ∧
      (D.q b) 1 < D.yj ∧ D.polygon.Visits (D.tailPt (4 * (b - (D.j + 1)) + 2)) ∧
      ∀ M < 4 * (b - (D.j + 1)) + 2,
        ¬D.polygon.Visits (D.tailPt M) ∧ D.polygon.vertexParity (D.tailPt M) = 0 := by
  classical
  have hex : ∃ M, M ≤ N ∧ D.polygon.Visits (D.tailPt M) := by
    by_contra hno
    push Not at hno
    have := D.tail_parity_zero (M := N) hno
    rw [hpar] at this
    exact absurd this (by decide)
  obtain ⟨M0, ⟨hM0N, hM0v⟩, hmin'⟩ : ∃ M0, (M0 ≤ N ∧ D.polygon.Visits (D.tailPt M0)) ∧
      ∀ m < M0, ¬(m ≤ N ∧ D.polygon.Visits (D.tailPt m)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hmin : ∀ m < M0, ¬D.polygon.Visits (D.tailPt m) := fun m hm hv =>
    hmin' m hm ⟨by omega, hv⟩
  have hM0lt : M0 < N := by
    rcases Nat.lt_or_ge M0 N with h | h
    · exact h
    · have hMN : M0 = N := by omega
      rw [hMN] at hM0v
      exact absurd hM0v hnv
  obtain ⟨hx, hy1, hy2⟩ := D.tail_meets (N := M0) (by omega) hM0v
  obtain ⟨b, hb⟩ : ∃ b, b = D.j + 1 + M0 / 4 := ⟨_, rfl⟩
  have hk4 : M0 % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hT : D.tailPt M0 = segPt (D.q b) (D.q (b + 1)) (M0 % 4) := by rw [hb]; rfl
  obtain ⟨hh, hyq⟩ := segPt_offcol (D.q_adj b) hk4 (c := D.xj) (m := 2)
    (y := (D.tailPt M0).2) (by norm_num) (by norm_num) (by rw [← hT]; exact Prod.ext hx rfl)
  have hk2 : M0 % 4 = 2 := by
    obtain ⟨-, -, hcol⟩ := hh
    dsimp only at hcol
    rcases segPt_cases (D.q_adj b) with ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ |
        ⟨h0, h1, e'⟩ <;> rw [e'] at hT <;> rw [hT] at hx <;> dsimp only at hx <;> omega
  have hM0 : M0 = 4 * (b - (D.j + 1)) + 2 := by omega
  refine ⟨b, by omega, by omega, by omega, hh, by omega, by omega, hM0 ▸ hM0v, ?_⟩
  intro M hM
  have hMv : ∀ m ≤ M, ¬D.polygon.Visits (D.tailPt m) := fun m hm => hmin m (by omega)
  exact ⟨hMv M le_rfl, D.tail_parity_zero hMv⟩

/-- The midpoint of a horizontal suffix bond is its suffix-walk point `4(k − j − 1) + 2`. -/
theorem tailPt_mid {k : ℕ} (hk : D.j + 1 ≤ k) {c r : ℤ}
    (hh : HorizontalAt (D.q k, D.q (k + 1)) c r) :
    D.tailPt (4 * (k - (D.j + 1)) + 2) = (4 * c + 2, 4 * r) := by
  have e1 : (4 * (k - (D.j + 1)) + 2) / 4 = k - (D.j + 1) := by omega
  have e2 : (4 * (k - (D.j + 1)) + 2) % 4 = 2 := by omega
  rw [tailPt, walkPt, e1, e2, show D.j + 1 + (k - (D.j + 1)) = k by omega]
  obtain ⟨h1, h2, h3⟩ := hh
  dsimp only at h1 h2 h3
  simp only [segPt, Prod.mk.injEq, Nat.cast_ofNat]
  omega

/-- **GEO5 (vi), consumer form: any suffix passage to a protected ray first crosses the
downward `g_j`-ray.**  If a suffix bond `q_k q_(k+1)` (`j + 1 ≤ k`, `k + 1 ≤ K`) hides a
protected `g_t` (horizontal in the column of `g_t`, below it), then an earlier suffix bond
`q_b q_(b+1)`, `j + 1 ≤ b < k`, is horizontal in the column of `g_j`, strictly between the
baseline and `g_j`; it is the first Γ-contact of the suffix walk, and every earlier suffix
point is off Γ with parity zero. -/
theorem first_crossing {t : ℕ} (ht : t < D.j)
    (heast : (D.P.vertexAt (t + 1)) 0 = (D.P.vertexAt t) 0 + 1 ∧
      (D.P.vertexAt (t + 1)) 1 = (D.P.vertexAt t) 1)
    (hvis : VisibleFrom (pathObstacles D.P) south (D.P.vertexAt t) (D.P.vertexAt (t + 1)))
    (hxt : (D.P.vertexAt t) 0 < D.xj) {k : ℕ} (hk : D.j + 1 ≤ k) (hkK : k + 1 ≤ D.K) {r : ℤ}
    (hhide : HorizontalAt (D.q k, D.q (k + 1)) ((D.P.vertexAt t) 0) r)
    (hr : r < (D.P.vertexAt t) 1) :
    ∃ b, D.j + 1 ≤ b ∧ b < k ∧ HorizontalAt (D.q b, D.q (b + 1)) D.xj ((D.q b) 1) ∧
      D.Y < (D.q b) 1 ∧ (D.q b) 1 < D.yj ∧
      D.polygon.Visits (D.tailPt (4 * (b - (D.j + 1)) + 2)) ∧
      ∀ M < 4 * (b - (D.j + 1)) + 2,
        ¬D.polygon.Visits (D.tailPt M) ∧ D.polygon.vertexParity (D.tailPt M) = 0 := by
  have hrY : D.Y + 2 ≤ r := by
    have := D.Y_low k (by omega)
    rw [← hhide.1]; exact this
  have hmid := D.tailPt_mid hk hhide
  obtain ⟨b, hb1, hb2, hb3, hh, hy1, hy2, hbv, hpre⟩ := D.first_entry
    (N := 4 * (k - (D.j + 1)) + 2) (by omega)
    (by rw [hmid]; exact D.ray_not_visits ht heast hvis hxt (by omega) (by omega))
    (by rw [hmid]; exact D.ray_parity ht heast hvis hxt (by omega) (by omega))
  exact ⟨b, hb1, by omega, hh, hy1, hy2, hbv, hpre⟩




end PumpPolygonData



/-- The global prefix minimum is attained (the canonical index `a`). -/
theorem exists_globalMin (P : LatticePath 2) (j : ℕ) :
    ∃ a ≤ j, ∀ s ≤ j, (P.vertexAt a) 0 ≤ (P.vertexAt s) 0 := by
  obtain ⟨a, ha, hmin⟩ := (Finset.range (j + 1)).exists_min_image (fun s => (P.vertexAt s) 0)
    ⟨0, by simp⟩
  exact ⟨a, by simpa [Nat.lt_succ_iff] using ha,
    fun s hs => hmin s (by simpa [Nat.lt_succ_iff] using hs)⟩

/-- A low baseline exists (at least two below every vertex of `q[0..K]`). -/
theorem exists_baseline (q : ℕ → Position 2) (K : ℕ) : ∃ Y : ℤ, ∀ v ≤ K, Y + 2 ≤ (q v) 1 := by
  obtain ⟨m, -, hmin⟩ := (Finset.range (K + 1)).exists_min_image (fun v => (q v) 1) ⟨0, by simp⟩
  exact ⟨(q m) 1 - 2, fun v hv => by
    have := hmin v (by simpa [Nat.lt_succ_iff] using hv); omega⟩

/-! ### The west case: VIS4 reflection of the whole data -/

theorem reflectPoint_zero (x : Point) : reflectPoint 0 x = (-x.1, x.2) := by
  simp [reflectPoint]

theorem reflectPosition_sub (i : Fin 2) (a b : Position 2) :
    reflectPosition i (a - b) = reflectPosition i a - reflectPosition i b := by
  funext k; simp only [reflectPosition, Pi.sub_apply]; split_ifs <;> ring



/-- Vertex access commutes with the VIS4 reflection of a lattice path. -/
theorem vertexAt_reflect (i : Fin 2) (P : LatticePath 2) (s : ℕ) :
    (LatticePath.reflect i P).vertexAt s = reflectPosition i (P.vertexAt s) := by
  have h0 : reflectPosition i (0 : Position 2) = 0 := by
    funext k; simp [reflectPosition]
  simp only [LatticePath.vertexAt, LatticePath.reflect, LatticePath.map]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P.vertices[s]? <;> simp [h0]

theorem length_reflect (i : Fin 2) (P : LatticePath 2) :
    (LatticePath.reflect i P).vertices.length = P.vertices.length := by
  simp [LatticePath.reflect, LatticePath.map]

@[simp] theorem reflectPosition_zero_fst (p : Position 2) : reflectPosition 0 p 0 = -p 0 :=
  (reflectPosition_zero_apply p).1

@[simp] theorem reflectPosition_zero_snd (p : Position 2) : reflectPosition 0 p 1 = p 1 :=
  (reflectPosition_zero_apply p).2



theorem unitStep_reflect {p q : Point} (h : UnitStep p q) :
    UnitStep (reflectPoint 0 p) (reflectPoint 0 q) := by
  rw [reflectPoint_zero, reflectPoint_zero]
  unfold UnitStep at h ⊢
  dsimp only
  omega

/-- South visibility of a bond of a path is transported by `x ↦ -x` (VIS4,
`visible_signTransport` with `obstacles_reflect`). -/
theorem visible_south_reflect (P : LatticePath 2) (s : ℕ) :
    VisibleFrom (pathObstacles (LatticePath.reflect 0 P)) south
        ((LatticePath.reflect 0 P).vertexAt s) ((LatticePath.reflect 0 P).vertexAt (s + 1)) ↔
      VisibleFrom (pathObstacles P) south (P.vertexAt s) (P.vertexAt (s + 1)) := by
  have h := visible_signTransport 0 (pathObstacles P) south (P.vertexAt s) (P.vertexAt (s + 1))
  rw [reflectDirection_zero_east.2.2.2] at h
  rw [vertexAt_reflect, vertexAt_reflect, obstacles_reflect]
  exact h

namespace ClosedWalk

/-- The reflection `x ↦ -x` of a closed microgrid walk. -/
def reflectX (w : ClosedWalk) : ClosedWalk where
  length := w.length
  vertex n := reflectPoint 0 (w.vertex n)
  step i hi := unitStep_reflect (w.step i hi)
  closed := by rw [w.closed]

@[simp] theorem reflectX_length (w : ClosedWalk) : w.reflectX.length = w.length := rfl

@[simp] theorem reflectX_vertex (w : ClosedWalk) (n : ℕ) :
    w.reflectX.vertex n = reflectPoint 0 (w.vertex n) := rfl









end ClosedWalk

/-- **GEO5 data, west case** (the VIS4 mirror of `PumpPolygonData`).  As
`PumpPolygonData`, with `g_i`, `g_j` pointing **west**, `g_j` south-visible in the whole of
`P`, `Δ_x < 0`, and `a` attaining the global prefix **maximum** `x_max = max x(P[0..j])`. -/
structure PumpPolygonDataWest where
  /-- The original path. -/
  P : LatticePath 2
  /-- First pump index. -/
  i : ℕ
  /-- Second pump index. -/
  j : ℕ
  hij : i < j
  hj : j + 1 < P.vertices.length
  west_i : (P.vertexAt (i + 1)) 0 = (P.vertexAt i) 0 - 1 ∧
    (P.vertexAt (i + 1)) 1 = (P.vertexAt i) 1
  west_j : (P.vertexAt (j + 1)) 0 = (P.vertexAt j) 0 - 1 ∧
    (P.vertexAt (j + 1)) 1 = (P.vertexAt j) 1
  vis_j : VisibleFrom (pathObstacles P) south (P.vertexAt j) (P.vertexAt (j + 1))
  dx_neg : (P.vertexAt j) 0 < (P.vertexAt i) 0
  /-- The positional pump sequence. -/
  q : ℕ → Position 2
  q_prefix : ∀ v ≤ j, q v = P.vertexAt v
  q_period : ∀ v, i ≤ v → q (v + (j - i)) = Position.translate (P.vertexAt j - P.vertexAt i) (q v)
  /-- Last index of the simple pump prefix. -/
  K : ℕ
  hK : j + 1 ≤ K
  q_simple : ∀ u ≤ K, ∀ v ≤ K, q u = q v → u = v
  /-- An index attaining the global prefix maximum of `x` over `P[0..j]`. -/
  a : ℕ
  a_le : a ≤ j
  a_max : ∀ s ≤ j, (P.vertexAt s) 0 ≤ (P.vertexAt a) 0
  /-- The low baseline. -/
  Y : ℤ
  Y_low : ∀ v ≤ K, Y + 2 ≤ (q v) 1

namespace PumpPolygonDataWest

variable (D : PumpPolygonDataWest)

private theorem rp0 (p : Position 2) : reflectPosition 0 p 0 = -p 0 :=
  (reflectPosition_zero_apply p).1
private theorem rp1 (p : Position 2) : reflectPosition 0 p 1 = p 1 :=
  (reflectPosition_zero_apply p).2

/-- **The VIS4 reflection of the whole west data** (`x ↦ -x` on `P` and `q`): east data. -/
def toEast : PumpPolygonData where
  P := LatticePath.reflect 0 D.P
  i := D.i
  j := D.j
  hij := D.hij
  hj := by rw [length_reflect]; exact D.hj
  east_i := by
    rw [vertexAt_reflect, vertexAt_reflect, rp0, rp0, rp1, rp1]
    exact ⟨by rw [D.west_i.1]; ring, D.west_i.2⟩
  east_j := by
    rw [vertexAt_reflect, vertexAt_reflect, rp0, rp0, rp1, rp1]
    exact ⟨by rw [D.west_j.1]; ring, D.west_j.2⟩
  vis_j := (visible_south_reflect D.P D.j).mpr D.vis_j
  dx_pos := by rw [vertexAt_reflect, vertexAt_reflect, rp0, rp0]; have := D.dx_neg; omega
  q v := reflectPosition 0 (D.q v)
  q_prefix v hv := by rw [D.q_prefix v hv, vertexAt_reflect]
  q_period v hv := by
    rw [D.q_period v hv, reflectPosition_translate, vertexAt_reflect, vertexAt_reflect,
      reflectPosition_sub]
  K := D.K
  hK := D.hK
  q_simple u hu v hv h := D.q_simple u hu v hv (reflectPosition_injective 0 h)
  a := D.a
  a_le := D.a_le
  a_min s hs := by
    rw [vertexAt_reflect, vertexAt_reflect, rp0, rp0]; have := D.a_max s hs; omega
  Y := D.Y
  Y_low v hv := by rw [rp1]; exact D.Y_low v hv

@[simp] theorem toEast_i : D.toEast.i = D.i := rfl
@[simp] theorem toEast_j : D.toEast.j = D.j := rfl
@[simp] theorem toEast_K : D.toEast.K = D.K := rfl
@[simp] theorem toEast_Y : D.toEast.Y = D.Y := rfl
@[simp] theorem toEast_q (v : ℕ) : D.toEast.q v = reflectPosition 0 (D.q v) := rfl
@[simp] theorem toEast_P_vertexAt (s : ℕ) :
    D.toEast.P.vertexAt s = reflectPosition 0 (D.P.vertexAt s) := vertexAt_reflect 0 D.P s











end PumpPolygonDataWest



/-! ### Non-vacuity -/

namespace PolygonExample


























end PolygonExample

end Planar
end Geometry
end Tile

end

/- Original source header (imports hoisted; attribution retained):
import Tile.Geometry.Planar.Polygon
-/
/- Source Tile.MW17.PumpVisibility; source SHA256 02cb1634c18acf9d5aea107a3e8b1aeb723615337cfc7197465432234bd9b199 -/
section
set_option autoImplicit false


/-!
# MW17: visibility survives pumping (VIS3′ core)

Plan §7.10 row `MW17/PumpVisibility` (contract: *position-only; no REP or simulation
hypothesis*), node VIS3′ (core form).  Paper proof: D r04 C.1 ("A geometric transfer
lemma"), checked by P r05 D1; formalization target D14 (D's finite-prefix global-minimum
polygon, `Geometry/Planar/Polygon`, GEO5); frozen one-line statement PLAN §7.8 row 37.

**Statement (east case, `pump_keeps_visible`).**  Let `P` be a finite simple lattice path,
`i < j`, `j + 1 < |P|`, with east bonds `g_i = P_i P_(i+1)` and `g_j = P_j P_(j+1)`, both
south-visible in the whole of `P`, and `Δ = P_j − P_i` with `Δ_x > 0`.  Let `q` satisfy the
positional pump equations (`q_v = P_v` for `v ≤ j`; `q_(v+d) = q_v + Δ` for `v ≥ i`,
`d = j − i`) and let `Q = q[0..K]`, `K ≥ j`, be simple.  Then every east bond `g_t`,
`t < j`, south-visible in the whole of `P` with `x(m_t) < x(m_j)`, is south-visible relative
to the bonds of `Q` (`pumpObstacles q K`).

**Proof (D r04 C.1).**  A bond `q_v q_(v+1)` with `v ≤ j` is a bond of `P` (`q_(j+1) = P_(j+1)`
because both selected bonds point east), so it does not hide `g_t`.  Suppose a suffix bond
`q_k q_(k+1)`, `k ≥ j + 1`, hides `g_t`.  Build the GEO5 polygon Γ for `Q` (wall at the
global minimum of `x` over `P[0..j]`, baseline below `Q`).  By GEO5 (vi) the suffix walk first
meets Γ at a horizontal suffix bond `q_b q_(b+1)`, `j + 1 ≤ b < k`, in the column of `g_j`,
strictly between the baseline and `g_j`, and every earlier suffix point is off Γ with parity
zero.  Rewind one period: `b' = b − d > i`, and `q_b = q_(b') + Δ`, `q_(b+1) = q_(b'+1) + Δ`, so
`q_(b') q_(b'+1)` is horizontal in the column of `g_i`, strictly below `g_i`.  If `b' ≤ j` it is
a bond of `P` hiding `g_i`, against the visibility of `g_i`.  If `b' ≥ j + 1`, its midpoint is an
earlier suffix point lying on the open downward ray of `g_i` above the baseline, which has
parity one by GEO5 (ii) (`t = i`, `x(m_i) < x(m_j)` from `Δ_x > 0`): contradiction with parity
zero.  No tile type, label, seed, maximality or later-high witness is used.

**West case (`pump_keeps_visible_west`).**  Mirror image: west bonds `g_i`, `g_j`, `Δ_x < 0`,
west `g_t` with `x(m_t) > x(m_j)`.  Obtained from the east case by the VIS4 reflection
`x ↦ −x` of the whole positional data (`LatticePath.reflect 0`, `visible_signTransport`); no
fixed-inventory reflection is involved.

## Exported declarations (plan §7.10 row `MW17/PumpVisibility`)

* `Tile.MW17.pumpObstacles`, `Tile.MW17.mem_pumpObstacles` — the bonds of `q[0..K]` as an
  obstacle set [VIS3′ interface].
* `Tile.MW17.pump_succ_j_east` — `q_(j+1) = P_(j+1)` for east selected bonds [VIS3′, VIS3e].
* `Tile.MW17.pump_keeps_visible` — **VIS3′ core** (east).
* `Tile.MW17.reflect_vertexAt`, `Tile.MW17.pumpObstacles_reflect` — reflection adapters.
* `Tile.MW17.pump_keeps_visible_west` — **VIS3′ core**, mirror for west bonds.
* Non-vacuity: `Tile.MW17.PumpVisibilityExample.example_keeps_visible` — the straight path
  `(0,0),(1,0),(2,0)` with `i = 0`, `j = 1`, pumped to `q_v = (v, 0)` and `K = 3`, protected
  `t = 0`.
-/

namespace Tile
namespace MW17

open Geometry Geometry.Planar





/-- For east bonds `g_i`, `g_j`, the first pumped position is `q_(j+1) = P_(j+1)`. -/
theorem pump_succ_j_east (P : LatticePath 2) {i j : ℕ} (hij : i < j)
    (east_i : (P.vertexAt (i + 1)) 0 = (P.vertexAt i) 0 + 1 ∧
      (P.vertexAt (i + 1)) 1 = (P.vertexAt i) 1)
    (east_j : (P.vertexAt (j + 1)) 0 = (P.vertexAt j) 0 + 1 ∧
      (P.vertexAt (j + 1)) 1 = (P.vertexAt j) 1)
    {q : ℕ → Position 2} (q_prefix : ∀ v ≤ j, q v = P.vertexAt v)
    (q_period : ∀ v, i ≤ v →
      q (v + (j - i)) = Position.translate (P.vertexAt j - P.vertexAt i) (q v)) :
    q (j + 1) = P.vertexAt (j + 1) := by
  have h := q_period (i + 1) (by omega)
  rw [show i + 1 + (j - i) = j + 1 by omega, q_prefix (i + 1) (by omega)] at h
  rw [h]
  apply position2_ext <;> simp only [Position.translate_apply, Pi.sub_apply] <;> omega

/-- **VIS3′ core (east; D r04 C.1).**  For a simple lattice path `P`, east bonds `g_i`, `g_j`
(`i < j`) south-visible in `P`, `Δ_x > 0`, a position sequence `q` with the positional pump
equations and a simple prefix `q[0..K]`, `K ≥ j`: every east bond `g_t`, `t < j`, south-visible
in `P` with `x(m_t) < x(m_j)`, is south-visible relative to the bonds of `q[0..K]`. -/
theorem pump_keeps_visible (P : LatticePath 2) {i j : ℕ} (hij : i < j)
    (hj : j + 1 < P.vertices.length)
    (east_i : (P.vertexAt (i + 1)) 0 = (P.vertexAt i) 0 + 1 ∧
      (P.vertexAt (i + 1)) 1 = (P.vertexAt i) 1)
    (east_j : (P.vertexAt (j + 1)) 0 = (P.vertexAt j) 0 + 1 ∧
      (P.vertexAt (j + 1)) 1 = (P.vertexAt j) 1)
    (vis_i : VisibleFrom (pathObstacles P) south (P.vertexAt i) (P.vertexAt (i + 1)))
    (vis_j : VisibleFrom (pathObstacles P) south (P.vertexAt j) (P.vertexAt (j + 1)))
    (dx_pos : (P.vertexAt i) 0 < (P.vertexAt j) 0)
    (q : ℕ → Position 2) (q_prefix : ∀ v ≤ j, q v = P.vertexAt v)
    (q_period : ∀ v, i ≤ v →
      q (v + (j - i)) = Position.translate (P.vertexAt j - P.vertexAt i) (q v))
    {K : ℕ} (hK : j ≤ K) (q_simple : ∀ u ≤ K, ∀ v ≤ K, q u = q v → u = v)
    {t : ℕ} (ht : t < j)
    (east_t : (P.vertexAt (t + 1)) 0 = (P.vertexAt t) 0 + 1 ∧
      (P.vertexAt (t + 1)) 1 = (P.vertexAt t) 1)
    (vis_t : VisibleFrom (pathObstacles P) south (P.vertexAt t) (P.vertexAt (t + 1)))
    (hxt : (P.vertexAt t) 0 < (P.vertexAt j) 0) :
    VisibleFrom (pumpObstacles q K) south (P.vertexAt t) (P.vertexAt (t + 1)) := by
  have hqj1 := pump_succ_j_east P hij east_i east_j q_prefix q_period
  -- bonds of `q` up to index `j` are bonds of `P`
  have hbondP : ∀ v ≤ j, (q v, q (v + 1)) ∈ pathObstacles P := by
    intro v hv
    have h2 : q (v + 1) = P.vertexAt (v + 1) := by
      rcases Nat.lt_or_ge v j with h | h
      · exact q_prefix (v + 1) h
      · rw [show v = j by omega]; exact hqj1
    rw [q_prefix v hv, h2]
    exact P.bond_vertexAt (by omega)
  intro s hs x hx hseg
  obtain ⟨v, hvK, rfl⟩ := hs
  rcases Nat.lt_or_ge j v with hv | hv
  swap
  · exact vis_t _ (hbondP v hv) x hx hseg
  -- a suffix bond hides `g_t`: build the GEO5 polygon
  obtain ⟨a, ha, hamin⟩ := exists_globalMin P j
  obtain ⟨Y, hY⟩ := exists_baseline q K
  let D : PumpPolygonData :=
    { P := P, i := i, j := j, hij := hij, hj := hj, east_i := east_i, east_j := east_j,
      vis_j := vis_j, dx_pos := dx_pos, q := q, q_prefix := q_prefix, q_period := q_period,
      K := K, hK := by omega, q_simple := q_simple, a := a, a_le := ha, a_min := hamin,
      Y := Y, Y_low := hY }
  have hht : HorizontalAt (P.vertexAt t, P.vertexAt (t + 1)) ((P.vertexAt t) 0)
      ((P.vertexAt t) 1) := ⟨rfl, east_t.2, Or.inl ⟨rfl, east_t.1⟩⟩
  obtain ⟨r, hr, hh⟩ := (southRay_hits_iff hht (D.q_adj v)).mp ⟨x, hx, hseg⟩
  obtain ⟨b, hb1, hbk, hbh, -, hbyj, -, hpre⟩ :=
    D.first_crossing ht east_t vis_t hxt (k := v) hv (by change v + 1 ≤ K; omega) hh hr
  change j + 1 ≤ b at hb1
  -- rewind one period
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + (j - i) := ⟨b - (j - i), by omega⟩
  have hb'i : i ≤ b' := by omega
  have hq0 := congrFun (q_period b' hb'i) 0
  have hq1 := congrFun (q_period b' hb'i) 1
  have hq0' := congrFun (q_period (b' + 1) (by omega)) 0
  have hq1' := congrFun (q_period (b' + 1) (by omega)) 1
  rw [show b' + 1 + (j - i) = b' + (j - i) + 1 by omega] at hq0' hq1'
  simp only [Position.translate_apply, Pi.sub_apply] at hq0 hq1 hq0' hq1'
  obtain ⟨-, hbh2, hbh3⟩ := hbh
  dsimp only at hbh2 hbh3
  change (q (b' + (j - i))) 1 < (P.vertexAt j) 1 at hbyj
  change (q (b' + (j - i) + 1)) 1 = (q (b' + (j - i))) 1 at hbh2
  change ((q (b' + (j - i))) 0 = (P.vertexAt j) 0 ∧
      (q (b' + (j - i) + 1)) 0 = (P.vertexAt j) 0 + 1) ∨
    ((q (b' + (j - i))) 0 = (P.vertexAt j) 0 + 1 ∧
      (q (b' + (j - i) + 1)) 0 = (P.vertexAt j) 0) at hbh3
  have hh' : HorizontalAt (q b', q (b' + 1)) ((P.vertexAt i) 0) ((q b') 1) := by
    refine ⟨rfl, ?_, ?_⟩
    · dsimp only; omega
    · dsimp only; omega
  have hr' : (q b') 1 < (P.vertexAt i) 1 := by omega
  have hhi : HorizontalAt (P.vertexAt i, P.vertexAt (i + 1)) ((P.vertexAt i) 0)
      ((P.vertexAt i) 1) := ⟨rfl, east_i.2, Or.inl ⟨rfl, east_i.1⟩⟩
  rcases Nat.lt_or_ge j b' with hb'j | hb'j
  · -- an earlier suffix point on the protected ray of `g_i`: parity one against parity zero
    have hmid := D.tailPt_mid (k := b') hb'j hh'
    have hzero := (hpre (4 * (b' - (j + 1)) + 2)
      (by change _ < 4 * (b' + (j - i) - (j + 1)) + 2; omega)).2
    rw [hmid] at hzero
    have hYb := D.Y_low b' (by change b' ≤ K; omega)
    change Y + 2 ≤ (q b') 1 at hYb
    have hone := D.ray_parity (t := i) hij east_i vis_i dx_pos (h := 4 * (q b') 1)
      (by change 4 * Y < 4 * (q b') 1; omega)
      (by change 4 * (q b') 1 < 4 * (P.vertexAt i) 1; omega)
    change D.polygon.vertexParity (4 * (P.vertexAt i) 0 + 2, 4 * (q b') 1) = 1 at hone
    rw [hone] at hzero
    exact absurd hzero (by decide)
  · -- a bond of `P` hiding `g_i`
    obtain ⟨x', hx', hseg'⟩ :=
      (southRay_hits_iff hhi (D.q_adj b')).mpr ⟨(q b') 1, hr', hh'⟩
    exact vis_i _ (hbondP b' hb'j) x' hx' hseg'

/-! ### West case by reflection -/

/-- Vertex access commutes with the reflection of a lattice path. -/
theorem reflect_vertexAt (k : Fin 2) (P : LatticePath 2) (s : ℕ) :
    (LatticePath.reflect k P).vertexAt s = reflectPosition k (P.vertexAt s) := by
  have h0 : reflectPosition k (0 : Position 2) = 0 := by
    funext a
    fin_cases k <;> fin_cases a <;> simp [reflectPosition]
  unfold LatticePath.vertexAt
  rw [LatticePath.reflect, LatticePath.map_vertices]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P.vertices[s]? <;> simp [h0]

/-- The reflected pump obstacles are the obstacles of the reflected sequence. -/
theorem pumpObstacles_reflect (k : Fin 2) (q : ℕ → Position 2) (K : ℕ) :
    pumpObstacles (fun v => reflectPosition k (q v)) K =
      reflectSegment k '' pumpObstacles q K := by
  ext s
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(q v, q (v + 1)), ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨s0, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, rfl⟩

/-- **VIS3′ core (west; mirror of `pump_keeps_visible`).**  West bonds `g_i`, `g_j`
south-visible in `P`, `Δ_x < 0`, the positional pump equations and a simple prefix
`q[0..K]`, `K ≥ j`: every west bond `g_t`, `t < j`, south-visible in `P` with
`x(m_t) > x(m_j)`, is south-visible relative to the bonds of `q[0..K]`. -/
theorem pump_keeps_visible_west (P : LatticePath 2) {i j : ℕ} (hij : i < j)
    (hj : j + 1 < P.vertices.length)
    (west_i : (P.vertexAt (i + 1)) 0 = (P.vertexAt i) 0 - 1 ∧
      (P.vertexAt (i + 1)) 1 = (P.vertexAt i) 1)
    (west_j : (P.vertexAt (j + 1)) 0 = (P.vertexAt j) 0 - 1 ∧
      (P.vertexAt (j + 1)) 1 = (P.vertexAt j) 1)
    (vis_i : VisibleFrom (pathObstacles P) south (P.vertexAt i) (P.vertexAt (i + 1)))
    (vis_j : VisibleFrom (pathObstacles P) south (P.vertexAt j) (P.vertexAt (j + 1)))
    (dx_neg : (P.vertexAt j) 0 < (P.vertexAt i) 0)
    (q : ℕ → Position 2) (q_prefix : ∀ v ≤ j, q v = P.vertexAt v)
    (q_period : ∀ v, i ≤ v →
      q (v + (j - i)) = Position.translate (P.vertexAt j - P.vertexAt i) (q v))
    {K : ℕ} (hK : j ≤ K) (q_simple : ∀ u ≤ K, ∀ v ≤ K, q u = q v → u = v)
    {t : ℕ} (ht : t < j)
    (west_t : (P.vertexAt (t + 1)) 0 = (P.vertexAt t) 0 - 1 ∧
      (P.vertexAt (t + 1)) 1 = (P.vertexAt t) 1)
    (vis_t : VisibleFrom (pathObstacles P) south (P.vertexAt t) (P.vertexAt (t + 1)))
    (hxt : (P.vertexAt j) 0 < (P.vertexAt t) 0) :
    VisibleFrom (pumpObstacles q K) south (P.vertexAt t) (P.vertexAt (t + 1)) := by
  set P' := LatticePath.reflect 0 P with hP'
  have hv : ∀ s, P'.vertexAt s = reflectPosition 0 (P.vertexAt s) := reflect_vertexAt 0 P
  have hc0 : ∀ p : Position 2, reflectPosition 0 p 0 = -p 0 :=
    fun p => (reflectPosition_zero_apply p).1
  have hc1 : ∀ p : Position 2, reflectPosition 0 p 1 = p 1 :=
    fun p => (reflectPosition_zero_apply p).2
  have hsouth : reflectDirection 0 south = south := reflectDirection_zero_east.2.2.2
  have hvis : ∀ s, VisibleFrom (pathObstacles P) south (P.vertexAt s) (P.vertexAt (s + 1)) →
      VisibleFrom (pathObstacles P') south (P'.vertexAt s) (P'.vertexAt (s + 1)) := by
    intro s h
    rw [hv, hv, hP', obstacles_reflect, ← hsouth]
    exact (visible_signTransport 0 _ _ _ _).mpr h
  have hlen : P'.vertices.length = P.vertices.length := by
    simp [hP', LatticePath.reflect, LatticePath.map_vertices]
  have heast : ∀ s, (P.vertexAt (s + 1)) 0 = (P.vertexAt s) 0 - 1 ∧
      (P.vertexAt (s + 1)) 1 = (P.vertexAt s) 1 →
      (P'.vertexAt (s + 1)) 0 = (P'.vertexAt s) 0 + 1 ∧
        (P'.vertexAt (s + 1)) 1 = (P'.vertexAt s) 1 := by
    intro s h
    rw [hv, hv, hc0, hc0, hc1, hc1]
    omega
  set q' : ℕ → Position 2 := fun v => reflectPosition 0 (q v) with hq'
  have hq'prefix : ∀ v ≤ j, q' v = P'.vertexAt v := by
    intro v hvj
    rw [hv]
    show reflectPosition 0 (q v) = _
    rw [q_prefix v hvj]
  have hq'period : ∀ v, i ≤ v →
      q' (v + (j - i)) = Position.translate (P'.vertexAt j - P'.vertexAt i) (q' v) := by
    intro v hvi
    show reflectPosition 0 (q (v + (j - i))) = Position.translate _ (reflectPosition 0 (q v))
    rw [q_period v hvi, hv, hv]
    apply position2_ext <;>
      simp only [Position.translate_apply, Pi.sub_apply, hc0, hc1] <;> ring
  have hq'simple : ∀ u ≤ K, ∀ v ≤ K, q' u = q' v → u = v := by
    intro u hu v hvK h
    exact q_simple u hu v hvK (reflectPosition_injective 0 h)
  have key := pump_keeps_visible P' hij (by rw [hlen]; exact hj) (heast i west_i)
    (heast j west_j) (hvis i vis_i) (hvis j vis_j)
    (by rw [hv, hv, hc0, hc0]; omega) q' hq'prefix hq'period hK hq'simple ht
    (heast t west_t) (hvis t vis_t) (by rw [hv, hv, hc0, hc0]; omega)
  rw [hv, hv, show q' = fun v => reflectPosition 0 (q v) from rfl, pumpObstacles_reflect,
    ← hsouth] at key
  exact (visible_signTransport 0 _ _ _ _).mp key

/-! ### Non-vacuity -/

namespace PumpVisibilityExample









end PumpVisibilityExample

end MW17
end Tile

end

/- Original source header (imports hoisted; attribution retained):
import Tile.MW17.Successful
import Tile.MW17.PumpVisibility
import Tile.ATAM.Paths.Pump
-/
/- Source Tile.MW17.Visibility; source SHA256 6a6eedc71b9d2da87891f691e486331949c5c62ed4ae733be766ae27ed582e6a -/
section
set_option autoImplicit false


/-!
# MW17: column order of visible bonds and pump-visibility consumers

Plan §7.10 row `MW17/Visibility` (contract: *supplied REP data; no Repeat import*), nodes
VIS2, VIS3′ (consumer form), VIS3e, P4L.  Paper proofs: D r04 C.2 (consumer form, endpoint `g_j`),
P r02 E2 and F r03 §C.2 (VIS3e, P4L), D r04 C.3 (consumer table), P r07 / D r08
"Supplied REP data" convention (PLAN §7.1 item 5: a data-only record, no `Repeat` import).

**Supplied REP data** (`RepData`).  For a planar typed path `P`, a sign `ε` (east for
`positive`), the integer column `c` of the line `ℓ` (`ℓ_x = c + 1/2`) and the scale `m`: indices
`p < i < j`, `j + 1 < |P|`; the bonds `g_p`, `g_i`, `g_j` horizontal with orientation `ε` and
south-visible in the whole of `P`; `g_p` in column `c`; equal output glue of `P_i` and `P_j` on
the face `ε`; `ε(x(P_i) − ℓ_x) > 0`; `εΔ_x ≥ 3m`; `|Δ_y| ≤ 3m`, `Δ = P_j − P_i`.  Its existence
(the REP producer) is not claimed here.

* **VIS2** (`visible_columnOrder`; MW17 Lemma 5.3 / Corollary 5.4 with the printed weak
  premise, P r02 E1, F r03 §C.1).  If `g_i`, `g_j` are bonds of orientation `ε`, both
  south-visible in the whole simple path, `ε x(m_i) < ε x(m_j)`, and a later vertex `P_k`,
  `k > max(i, j)`, is weakly right of, weakly left of, or weakly above every vertex of
  `P[min..max]`, then `i < j`.  Proof (east): otherwise `j + 2 ≤ i` and the six-piece polygon
  (arc `P[j+1..i]`, half-edge to `m_i`, downward `g_i`-ray, baseline below `P`, upward `g_j`-ray,
  half-edge `m_j → P_(j+1)`; `OrderPolygonData`) is a simple cycle; `4P_(i+1)` has GEO1 parity
  one (test column `x = 4x_i + 3`), `4P_k` has parity zero (outside a box bounded by the
  witness coordinate), and the microgrid walk along `P[i+1..k]` meets no polygon point
  (simplicity of `P`, whole-`P` visibility of `g_i` and `g_j`, the baseline).  West: VIS4
  reflection.  The left clause is an addition; the printed right-or-above clause is covered.
* **VIS3′, consumer form** (`pump_keeps_visible_of_rep`).  For any simple prefix
  `Q = q[0..r)`, `r > j`, of the pump word, `g_p` and `g_i` stay south-visible in `Q`.  The
  column order needed by the core is read off the supplied data:
  `ε x(m_p) < ε x(m_i) < ε x(m_j)` (from `ε(x(P_i) − ℓ_x) > 0` and `εΔ_x > 0`); the original
  h-tile is not needed for it.
* **VIS3e** (`pump_join_visible`).  If `Q = q[0..r)` stops at `r` because `q_r` lies on a
  configuration `σ` avoided by `P` (the seed) or repeats an earlier position, then `r > j + 1`:
  the joining node `q_(j+1)` is at the original position `P_(j+1)`, `q_j = P_j` (same tile, same
  output glue), the step `q_j → q_(j+1)` is positive, the bond `g_j` is a bond of `Q`, and if
  `g_i` is visible in `Q` then so is `g_j` (an obscuring bond after `j` rewinds by one period to
  an obscurer of `g_i`; both endpoint indices exceed `i`).
* **P4L** (`pump_lowestCrossing_preserved`).  For every simple prefix `Q = q[0..r)`, `r > j`,
  the original `g_p` (typed endpoints unchanged) is a bond of `Q` and is the unique
  south-visible horizontal bond of `Q` in column `c`, i.e. the unique lowest crossing of `ℓ`.

## Exported declarations (plan §7.10 row `MW17/Visibility`)

* `Tile.MW17.SignedAt`, `Tile.MW17.VisibleAt`, `Tile.MW17.bondColumn`,
  `Tile.MW17.SignedAt.horizontalAt` — signed horizontal bonds and their columns.
* `Tile.MW17.horizontalAt_translate` — translation of horizontal bonds.
* `Tile.MW17.pump_succ_j`, `Tile.MW17.pump_adj` — positional pump: `q_(j+1) = P_(j+1)` for
  equally oriented selected bonds, and consecutive pump positions are adjacent.
* `Tile.MW17.pump_keeps_visible_signed` — VIS3′ core for either sign (from
  `MW17/PumpVisibility`).
* `Tile.MW17.pump_join_visible_pos` — VIS3e, positional core.
* `Tile.ATAM.Paths.TypedPath.toLatticePath_vertexAt`,
  `Tile.MW17.pumpPrefix_obstacles`, `Tile.MW17.pumpPrefix_simple`,
  `Tile.MW17.pumpPos_prefix`, `Tile.MW17.pumpPos_period` — typed pump-prefix adapters.
* `Tile.MW17.bondIndex_eq_of_visible` — a bond in the column of a visible east bond, not
  above it, is that bond [VIS2 support].
* `Tile.MW17.OrderPolygonData` (+ `.polygon`, `.polygon_isSimple`, `.g1`–`.g6`, `.vertex`,
  `.visits_cases`, `.col3_not_visits`, `.walk_not_visits`, `.walk_parity`, `.succ_i_parity`,
  `.witness_parity`, `.false_of_witness` and the piece lemmas) — the checked six-piece polygon
  of P r02 E1 (VIS2 construction).
* `Tile.MW17.exists_pathBaseline` — a baseline below a finite path.
* `Tile.MW17.visible_columnOrder_east` — **VIS2**, Lemma 5.3 (east).
* `Tile.MW17.visible_columnOrder` — **VIS2**, Lemma 5.3 and Corollary 5.4 (either sign).
* `Tile.MW17.visibleAt_reflect`, `Tile.MW17.signedAt_reflect` — VIS4 transport adapters.
* `Tile.MW17.RepData` (+ `.hj`, `.q`, `.col_order`) — supplied REP data.
* `Tile.MW17.pump_keeps_visible_of_rep` — **VIS3′ consumer**.
* `Tile.MW17.pump_join_visible` — **VIS3e**.
* `Tile.MW17.pump_lowestCrossing_preserved` — **P4L**.
* Non-vacuity (`Tile.MW17.VisibilityExample`): the row path `(0,0),…,(5,0)` over the one-port
  unit law with `p = 0`, `i = 1`, `j = 4`, `ε = east`, `c = 0`, `m = 1`; its pump word is the
  row `(v, 0)`; the prefix `q[0..8)` stops at a blocking cell `(8, 0)`; all three consumers
  apply (`example_keeps_visible`, `example_join_visible`, `example_lowestCrossing`); VIS2 applies
  to the row path (`example_columnOrder_east`) and to its reflection
  (`example_columnOrder_west`).
-/

namespace Tile

open Geometry Geometry.Planar

namespace ATAM
namespace Paths
namespace TypedPath





end TypedPath
end Paths
end ATAM

namespace MW17

open ATAM ATAM.Paths

/-! ### Signed horizontal bonds -/







theorem SignedAt.horizontalAt {P : LatticePath 2} {ε : AxisSign} {s : ℕ}
    (h : SignedAt P ε s) :
    HorizontalAt (P.vertexAt s, P.vertexAt (s + 1)) (bondColumn P ε s) ((P.vertexAt s) 1) := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨rfl, h1, ?_⟩
  cases ε
  · right
    show (P.vertexAt s) 0 = (P.vertexAt s) 0 - 1 + 1 ∧
      (P.vertexAt (s + 1)) 0 = (P.vertexAt s) 0 - 1
    simp only [AxisSign.coefficient] at h0
    omega
  · left
    show (P.vertexAt s) 0 = (P.vertexAt s) 0 ∧ (P.vertexAt (s + 1)) 0 = (P.vertexAt s) 0 + 1
    simp only [AxisSign.coefficient] at h0
    omega

/-- Translating both endpoints of a horizontal bond translates its column and row. -/
theorem horizontalAt_translate (w a b : Position 2) (c r : ℤ) :
    HorizontalAt (Position.translate w a, Position.translate w b) c r ↔
      HorizontalAt (a, b) (c - w 0) (r - w 1) := by
  simp only [HorizontalAt, Position.translate_apply]
  omega

/-! ### Positional pump facts for equally oriented selected bonds -/

section Positional

variable (P : LatticePath 2) {i j : ℕ} (hij : i < j) {q : ℕ → Position 2}
  (q_prefix : ∀ v ≤ j, q v = P.vertexAt v)
  (q_period : ∀ v, i ≤ v →
    q (v + (j - i)) = Position.translate (P.vertexAt j - P.vertexAt i) (q v))
include hij q_prefix q_period

/-- For equally oriented selected bonds, the first pumped position is `q_(j+1) = P_(j+1)`. -/
theorem pump_succ_j {ε : AxisSign} (sign_i : SignedAt P ε i) (sign_j : SignedAt P ε j) :
    q (j + 1) = P.vertexAt (j + 1) := by
  have h := q_period (i + 1) (by omega)
  rw [show i + 1 + (j - i) = j + 1 by omega, q_prefix (i + 1) (by omega)] at h
  rw [h]
  obtain ⟨hi0, hi1⟩ := sign_i
  obtain ⟨hj0, hj1⟩ := sign_j
  apply position2_ext <;> simp only [Position.translate_apply, Pi.sub_apply] <;> omega

/-- Consecutive pump positions are grid-adjacent (given adjacency along `P[0..j]`). -/
theorem pump_adj (hj : j < P.vertices.length) (v : ℕ) : Adjacent (q v) (q (v + 1)) := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    by_cases hv : v < j
    · rw [q_prefix v hv.le, q_prefix (v + 1) hv]
      exact P.adjacent_vertexAt (by omega)
    · have hw : i ≤ v - (j - i) := by omega
      rw [show v = v - (j - i) + (j - i) by omega,
        show v - (j - i) + (j - i) + 1 = v - (j - i) + 1 + (j - i) by omega,
        q_period _ hw, q_period _ (by omega)]
      exact (ih _ (by omega)).translate _

end Positional

/-- **VIS3′ core, either sign.**  The east case is `pump_keeps_visible`, the west case
`pump_keeps_visible_west`; the column order is `ε x_t < ε x_j` and the displacement condition
`εΔ_x > 0`. -/
theorem pump_keeps_visible_signed (P : LatticePath 2) (ε : AxisSign) {i j : ℕ} (hij : i < j)
    (hj : j + 1 < P.vertices.length) (sign_i : SignedAt P ε i) (sign_j : SignedAt P ε j)
    (vis_i : VisibleAt P i) (vis_j : VisibleAt P j)
    (hdx : 0 < ε.coefficient * ((P.vertexAt j) 0 - (P.vertexAt i) 0))
    (q : ℕ → Position 2) (q_prefix : ∀ v ≤ j, q v = P.vertexAt v)
    (q_period : ∀ v, i ≤ v →
      q (v + (j - i)) = Position.translate (P.vertexAt j - P.vertexAt i) (q v))
    {K : ℕ} (hK : j ≤ K) (q_simple : ∀ u ≤ K, ∀ v ≤ K, q u = q v → u = v)
    {t : ℕ} (ht : t < j) (sign_t : SignedAt P ε t) (vis_t : VisibleAt P t)
    (hxt : ε.coefficient * (P.vertexAt t) 0 < ε.coefficient * (P.vertexAt j) 0) :
    VisibleFrom (pumpObstacles q K) south (P.vertexAt t) (P.vertexAt (t + 1)) := by
  obtain ⟨hi0, hi1⟩ := sign_i
  obtain ⟨hj0, hj1⟩ := sign_j
  obtain ⟨ht0, ht1⟩ := sign_t
  cases ε
  · simp only [AxisSign.coefficient] at hi0 hj0 ht0 hdx hxt
    exact pump_keeps_visible_west P hij hj ⟨by omega, hi1⟩ ⟨by omega, hj1⟩ vis_i vis_j
      (by omega) q q_prefix q_period hK q_simple ht ⟨by omega, ht1⟩ vis_t (by omega)
  · simp only [AxisSign.coefficient] at hi0 hj0 ht0 hdx hxt
    exact pump_keeps_visible P hij hj ⟨hi0, hi1⟩ ⟨hj0, hj1⟩ vis_i vis_j (by omega) q q_prefix
      q_period hK q_simple ht ⟨ht0, ht1⟩ vis_t (by omega)

/-- **VIS3e, positional core** (P r02 E2, F r03 §C.2, D r04 C.2).  For equally oriented
selected bonds `g_i`, `g_j` with `g_j` south-visible in `P`, and a prefix `q[0..K]`,
`K ≥ j + 1`: the joining bond `q_j q_(j+1)` is `g_j` and lies in `q[0..K]`; if `g_i` is
south-visible relative to `q[0..K]`, so is `g_j`. -/
theorem pump_join_visible_pos (P : LatticePath 2) (ε : AxisSign) {i j : ℕ} (hij : i < j)
    (hj : j + 1 < P.vertices.length) (sign_i : SignedAt P ε i) (sign_j : SignedAt P ε j)
    (vis_j : VisibleAt P j)
    (q : ℕ → Position 2) (q_prefix : ∀ v ≤ j, q v = P.vertexAt v)
    (q_period : ∀ v, i ≤ v →
      q (v + (j - i)) = Position.translate (P.vertexAt j - P.vertexAt i) (q v))
    {K : ℕ} (hK : j + 1 ≤ K)
    (hvisQ : VisibleFrom (pumpObstacles q K) south (P.vertexAt i) (P.vertexAt (i + 1))) :
    q j = P.vertexAt j ∧ q (j + 1) = P.vertexAt (j + 1) ∧
      (P.vertexAt j, P.vertexAt (j + 1)) ∈ pumpObstacles q K ∧
      VisibleFrom (pumpObstacles q K) south (P.vertexAt j) (P.vertexAt (j + 1)) := by
  have hqj1 := pump_succ_j P hij q_prefix q_period sign_i sign_j
  have hqj := q_prefix j le_rfl
  have hadj := pump_adj P hij q_prefix q_period (by omega)
  refine ⟨hqj, hqj1, ⟨j, hK, by rw [hqj, hqj1]⟩, ?_⟩
  have hbondP : ∀ v ≤ j, (q v, q (v + 1)) ∈ pathObstacles P := by
    intro v hv
    have h2 : q (v + 1) = P.vertexAt (v + 1) := by
      rcases Nat.lt_or_ge v j with h | h
      · exact q_prefix (v + 1) h
      · rw [show v = j by omega]; exact hqj1
    rw [q_prefix v hv, h2]
    exact P.bond_vertexAt (by omega)
  intro s hs x hx hseg
  obtain ⟨v, hvK, rfl⟩ := hs
  rcases Nat.lt_or_ge j v with hv | hv
  swap
  · exact vis_j _ (hbondP v hv) x hx hseg
  obtain ⟨r, hr, hh⟩ := (southRay_hits_iff sign_j.horizontalAt (hadj v)).mp ⟨x, hx, hseg⟩
  -- rewind one period
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + (j - i) := ⟨v - (j - i), by omega⟩
  have hv'i : i ≤ v' := by omega
  rw [q_period v' hv'i, show v' + (j - i) + 1 = v' + 1 + (j - i) by omega,
    q_period (v' + 1) (by omega), horizontalAt_translate] at hh
  have hcol : bondColumn P ε j - (P.vertexAt j - P.vertexAt i) 0 = bondColumn P ε i := by
    obtain ⟨hi0, -⟩ := sign_i
    obtain ⟨hj0, -⟩ := sign_j
    cases ε <;> simp only [bondColumn, Pi.sub_apply] <;> omega
  rw [hcol] at hh
  have hrow : r - (P.vertexAt j - P.vertexAt i) 1 < (P.vertexAt i) 1 := by
    simp only [Pi.sub_apply]; omega
  obtain ⟨x', hx', hseg'⟩ :=
    (southRay_hits_iff sign_i.horizontalAt (hadj v')).mpr ⟨_, hrow, hh⟩
  exact hvisQ _ ⟨v', by omega, rfl⟩ x' hx' hseg'

/-! ### Typed pump prefixes -/

section Typed











end Typed

/-! ### Supplied REP data -/





namespace RepData











end RepData







/-! ### VIS2: the column order of visible bonds (Lemma 5.3 / Corollary 5.4) -/





namespace OrderPolygonData






















/-! The six pieces (P r02 E1), each from its first point on the 4× microgrid: the arc
`P[j+1..i]`, the half-edge `P_i → m_i`, the downward `g_i`-ray to the baseline, the baseline
east to the column of `m_j`, the upward `g_j`-ray to `m_j`, the half-edge `m_j → P_(j+1)`. -/

















































/-! #### The arc against the other pieces -/





















/-! #### Exterior bounds -/







/-! #### The walk `P[i+1..k]` avoids the polygon -/











end OrderPolygonData











/-! ### Non-vacuity -/

namespace VisibilityExample









































end VisibilityExample

end MW17
end Tile

end

open Tile Tile.ATAM Tile.Geometry Tile.Blocks MW17

theorem solution : MW17.P2MStage1Draft.node_geometry15 := by
  exact ⟨@Tile.Geometry.LatticePath.adjacent_vertexAt,
    @Tile.Geometry.LatticePath.bond_vertexAt,
    @Tile.Geometry.LatticePath.vertexAt_eq,
    @Tile.Geometry.LatticePath.vertexAt_inj,
    @Tile.Geometry.Planar.PumpPolygonData.Y_low,
    @Tile.Geometry.Planar.PumpPolygonData.first_crossing,
    @Tile.Geometry.Planar.PumpPolygonData.q_adj,
    @Tile.Geometry.Planar.PumpPolygonData.ray_parity,
    @Tile.Geometry.Planar.PumpPolygonData.tailPt_mid,
    @Tile.Geometry.Planar.exists_baseline,
    @Tile.Geometry.Planar.exists_globalMin,
    @Tile.MW17.SignedAt.horizontalAt,
    @Tile.MW17.pump_adj,
    @Tile.MW17.pump_join_visible_pos,
    @Tile.MW17.pump_keeps_visible_signed⟩
