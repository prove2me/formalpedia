-- Prove2me | solution 1 for MW17.stage2_combination
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-13T13:26:19.529935+00:00
-- url     : https://prove2.me/submissions/12f39d65-3d01-4bbd-b10b-7e1397a58183

import Theorems.hex_0b.hex_f9.Thm_MW17_stage2_T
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
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.RelClasses
import Definitions.hex_a9.hex_f0.Def_Tile_Simulation_Dynamics_r3
import Definitions.hex_c9.hex_3e.Def_Tile_Simulation_CleanConfinement_r3
import Definitions.hex_7d.hex_7b.Def_Tile_ATAM_System_r3
import Definitions.hex_31.hex_2f.Def_Tile_ATAM_Terminal_r3
import Definitions.hex_ad.hex_ef.Def_Tile_Simulation_Productions_r3
import Definitions.hex_70.hex_d2.Def_Tile_Simulation_IntrinsicUniversality_r3
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.Range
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


/-! Exact structural adapters for the six reviewed proposition facades.
Source174d285, Lean4.30.0/c5ea. Verification receipts external; publication HOLD.
No mathematical node conclusion is assumed or proved here. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MW17.P2MStage2Adapters
open Tile Tile.ATAM Tile.Geometry Tile.Blocks MW17 MW17.P2MStage1Draft
universe v

/-- The three explicit fields reconstruct precisely the native Prop structure. -/
theorem shapeFields_iff_shapeFacts {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (N : ℕ) (m : ℕ+) :
    (ZoneField S N m ∧ CageField S m ∧ TerminalTopField S N m) ↔ ShapeFacts S N m := by
  constructor
  · rintro ⟨z, c, t⟩
    exact ⟨z, c, t⟩
  · intro h
    exact ⟨h.zone, h.seedCage, h.terminalTop⟩

/-- Whole-function equality pins every native binder and the side-dependent window. -/
theorem window_eq_inWindow : @_root_.MW17.P2MStage1Draft.Window.{v} = @MW17.InWindow.{v} := rfl

/-- Whole-function equality pins the two adjacent horizontal midpoint exclusions. -/
theorem seedClear_eq_seedClearOf : @SeedClear.{v} = @MW17.SeedClearOf.{v} := rfl

/-- Both directions retain the same s,k,D and all eight native fields. -/
theorem recordFields_iff_nonemptyRecord {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (m : ℕ+) (P : List (PTile Label)) :
    (∃ (s : Side) (k : ℕ) (D : List (PTile Label)), RecordFields S m P s k D) ↔
      Nonempty (Record S m P) := by
  constructor
  · rintro ⟨s, k, D, vis, encl, low, same, turn, cut, full, clear⟩
    cases s with
    | plus => exact ⟨⟨.plus, k, D, vis, encl, low, same, turn, cut, full, clear⟩⟩
    | minus => exact ⟨⟨.minus, k, D, vis, encl, low, same, turn, cut, full, clear⟩⟩
  · rintro ⟨r⟩
    rcases r with ⟨s, k, D, vis, encl, low, same, turn, cut, full, clear⟩
    cases s with
    | plus => exact ⟨.plus, k, D, vis, encl, low, same, turn, cut, full, clear⟩
    | minus => exact ⟨.minus, k, D, vis, encl,low, same, turn, cut, full, clear⟩

/-- Native Epre keeps the complete dropLast prefix, not one tile or the full branch. -/
theorem Epre_rfl {Label : Type v} [DecidableEq Label]
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} (r : Record S m P) :
    MW17.LemmaS.Epre r = P.take (r.k + 1) ++ r.D.dropLast := rfl

/-- Value equality for the exact native assembly used by Lemma T. -/
theorem Epre_asm_rfl {Label : Type v} [DecidableEq Label]
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} (r : Record S m P) :
    Tile.ATAM.Paths.TypedWord.asm (MW17.LemmaS.Epre r) =
      Tile.ATAM.Paths.TypedWord.asm (P.take (r.k + 1) ++ r.D.dropLast) := rfl

end MW17.P2MStage2Adapters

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

/-- A finite family of integers has a lower bound. -/
theorem exists_lower_bound (f : ℕ → ℤ) (n : ℕ) : ∃ M, ∀ i < n, M ≤ f i := by
  induction n with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨min M (f n), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact le_trans (min_le_left _ _) (hM i h)
    · subst h; exact min_le_right _ _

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
variable {A B C D : Seg}



theorem cat4_mem {p : Point} :
    (((A.cat B).cat C).cat D).Mem p ↔ A.Mem p ∨ B.Mem p ∨ C.Mem p ∨ D.Mem p := by
  simp only [cat_mem, or_assoc]

theorem cat4_f_A {t : ℕ} (ht : t < A.n) : (((A.cat B).cat C).cat D).f t = A.f t := by
  rw [cat_f_left _ _ (show t < ((A.cat B).cat C).n by rw [cat_n, cat_n]; omega),
    cat_f_left _ _ (show t < (A.cat B).n by rw [cat_n]; omega), cat_f_left _ _ ht]

theorem cat4_f_B {t : ℕ} (ht : t < B.n) : (((A.cat B).cat C).cat D).f (A.n + t) = B.f t := by
  rw [cat_f_left _ _ (show A.n + t < ((A.cat B).cat C).n by rw [cat_n, cat_n]; omega),
    cat_f_left _ _ (show A.n + t < (A.cat B).n by rw [cat_n]; omega), cat_f_right]

theorem cat4_f_C {t : ℕ} (ht : t < C.n) :
    (((A.cat B).cat C).cat D).f (A.n + B.n + t) = C.f t := by
  rw [cat_f_left _ _ (show A.n + B.n + t < ((A.cat B).cat C).n by rw [cat_n, cat_n]; omega)]
  exact cat_f_right (A.cat B) C t

theorem cat4_f_D (t : ℕ) : (((A.cat B).cat C).cat D).f (A.n + B.n + C.n + t) = D.f t :=
  cat_f_right _ D t

theorem cat4_f_last (hD : 0 < D.n) :
    (((A.cat B).cat C).cat D).f ((((A.cat B).cat C).cat D).n - 1) = D.f (D.n - 1) :=
  cat_f_last _ _ hD

theorem cat4_steps (hA : A.Steps) (hB : B.Steps) (hC : C.Steps) (hD : D.Steps)
    (pB : 0 < B.n) (pC : 0 < C.n)
    (j1 : UnitStep (A.f (A.n - 1)) (B.f 0)) (j2 : UnitStep (B.f (B.n - 1)) (C.f 0))
    (j3 : UnitStep (C.f (C.n - 1)) (D.f 0)) : (((A.cat B).cat C).cat D).Steps :=
  cat_steps (cat_steps (cat_steps hA hB fun _ _ => j1) hC
    fun _ _ => by rw [cat_f_last A B pB]; exact j2) hD
    fun _ _ => by rw [cat_f_last (A.cat B) C pC]; exact j3

theorem cat4_inj (hA : A.Inj) (hB : B.Inj) (hC : C.Inj) (hD : D.Inj)
    (dAB : ∀ p, A.Mem p → B.Mem p → False) (dAC : ∀ p, A.Mem p → C.Mem p → False)
    (dAD : ∀ p, A.Mem p → D.Mem p → False) (dBC : ∀ p, B.Mem p → C.Mem p → False)
    (dBD : ∀ p, B.Mem p → D.Mem p → False) (dCD : ∀ p, C.Mem p → D.Mem p → False) :
    (((A.cat B).cat C).cat D).Inj := by
  refine cat_inj (cat_inj (cat_inj hA hB dAB) hC ?_) hD ?_
  · intro p h1 h2
    rcases cat_mem.1 h1 with h1 | h1
    · exact dAC p h1 h2
    · exact dBC p h1 h2
  · intro p h1 h2
    rcases cat_mem.1 h1 with h1 | h1
    · rcases cat_mem.1 h1 with h1 | h1
      · exact dAD p h1 h2
      · exact dBD p h1 h2
    · exact dCD p h1 h2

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
theorem horiz_f (x0 y σ : ℤ) (n i : ℕ) : (horiz x0 y σ n).f i = (x0 + σ * i, y) := rfl

theorem vert_mem {x y0 σ : ℤ} {n : ℕ} {p : Point} :
    (vert x y0 σ n).Mem p ↔ ∃ i < n, p = (x, y0 + σ * i) := by
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

theorem horiz_mem {x0 y σ : ℤ} {n : ℕ} {p : Point} :
    (horiz x0 y σ n).Mem p ↔ ∃ i < n, p = (x0 + σ * i, y) := by
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

theorem unitStep_vert (x y σ : ℤ) (hσ : σ = 1 ∨ σ = -1) : UnitStep (x, y) (x, y + σ) := by
  unfold UnitStep
  rcases hσ with rfl | rfl
  · right; right; left; exact ⟨rfl, rfl⟩
  · right; right; right; exact ⟨rfl, by ring⟩

theorem unitStep_horiz (x y σ : ℤ) (hσ : σ = 1 ∨ σ = -1) : UnitStep (x, y) (x + σ, y) := by
  unfold UnitStep
  rcases hσ with rfl | rfl
  · left; exact ⟨rfl, rfl⟩
  · right; left; exact ⟨by ring, rfl⟩

theorem vert_steps (x y0 σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ) : (vert x y0 σ n).Steps := by
  intro i _
  rw [vert_f, vert_f, show y0 + σ * ((i + 1 : ℕ) : ℤ) = (y0 + σ * i) + σ by push_cast; ring]
  exact unitStep_vert _ _ _ hσ

theorem horiz_steps (x0 y σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ) : (horiz x0 y σ n).Steps := by
  intro i _
  rw [horiz_f, horiz_f, show x0 + σ * ((i + 1 : ℕ) : ℤ) = (x0 + σ * i) + σ by push_cast; ring]
  exact unitStep_horiz _ _ _ hσ

theorem vert_inj (x y0 σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ) : (vert x y0 σ n).Inj := by
  intro i _ j _ h
  simp only [vert, Prod.mk.injEq] at h
  rcases hσ with rfl | rfl <;> omega

theorem horiz_inj (x0 y σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ) : (horiz x0 y σ n).Inj := by
  intro i _ j _ h
  simp only [horiz, Prod.mk.injEq] at h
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

theorem vp_vert (w : ClosedWalk) (x y0 σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ)
    (hoff : ∀ i ≤ n, ¬ w.Visits (x, y0 + σ * i)) :
    w.vertexParity (x, y0 + σ * n) = w.vertexParity (x, y0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih (fun i hi => hoff i (by omega))]
    refine (w.vertexParity_eq_of_unitStep ?_ (hoff n (by omega)) (hoff (n + 1) le_rfl)).symm
    rw [show y0 + σ * ((n + 1 : ℕ) : ℤ) = (y0 + σ * n) + σ by push_cast; ring]
    exact unitStep_vert _ _ _ hσ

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
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
-/
/- Source lemmas.RepKey; source SHA256 db07e9fb0644005afeeb056a69c545991e5d14ce6d6e04a9be91cd74fd128e4a -/
section
set_option autoImplicit false


/-!
# KEY: column order of south-visible horizontal glues (abstract lattice form)

A simple unit-step lattice path `p_k = (X k, Y k)`, `k ≤ n`, whose last point is strictly
highest.  If `a < b` are south-visible horizontal edges in different columns, the later one
points away from the earlier one.  Proof: a mod-2 counting function `G` (number of bridge
vertices below a point with a left neighbour, plus a closure term) is invariant along the
suffix after `b`, equals `0` at the top and `1` right after `b`.  No Jordan curve theorem.
See `notes/KEY-column-order.md`.
-/

namespace MW17.RepKey

open Finset

theorem zmod2_add_self (t : ZMod 2) : t + t = 0 := by
  revert t; decide

theorem tele (f : ℕ → ZMod 2) (a : ℕ) : ∀ c, a ≤ c →
    ∑ j ∈ Ico a c, (f j + f (j + 1)) = f a + f c := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => rw [Finset.Ico_self, Finset.sum_empty, zmod2_add_self]
  | succ c hac ih =>
    rw [Finset.sum_Ico_succ_top hac, ih]
    generalize f a = u
    generalize f c = v
    generalize f (c + 1) = w
    revert u v w
    decide

variable (X Y : ℕ → ℤ) (a b : ℕ)

/-- Unit steps. -/
def Adj (n : ℕ) : Prop := ∀ j, j < n →
  (Y (j + 1) = Y j ∧ (X (j + 1) = X j + 1 ∨ X (j + 1) = X j - 1)) ∨
  (X (j + 1) = X j ∧ (Y (j + 1) = Y j + 1 ∨ Y (j + 1) = Y j - 1))

/-- `(x, y)` is not a bridge vertex `p_k`, `a < k ≤ b`. -/
def OffV (x y : ℤ) : Prop := ∀ k, a + 1 ≤ k → k ≤ b → ¬ (X k = x ∧ Y k = y)

/-- Edge `j` is horizontal, below `y`, and its right endpoint is a bridge vertex in column `x`. -/
def Lt (x y : ℤ) (j : ℕ) : ZMod 2 :=
  (if Y (j + 1) = Y j ∧ Y j < y ∧ X (j + 1) = X j + 1 ∧ a + 1 ≤ j + 1 ∧ j + 1 ≤ b ∧
      X (j + 1) = x then 1 else 0) +
  (if Y (j + 1) = Y j ∧ Y j < y ∧ X (j + 1) = X j - 1 ∧ a + 1 ≤ j ∧ j ≤ b ∧
      X j = x then 1 else 0)

/-- Same with the left endpoint. -/
def Rt (x y : ℤ) (j : ℕ) : ZMod 2 :=
  (if Y (j + 1) = Y j ∧ Y j < y ∧ X (j + 1) = X j + 1 ∧ a + 1 ≤ j ∧ j ≤ b ∧
      X j = x then 1 else 0) +
  (if Y (j + 1) = Y j ∧ Y j < y ∧ X (j + 1) = X j - 1 ∧ a + 1 ≤ j + 1 ∧ j + 1 ≤ b ∧
      X (j + 1) = x then 1 else 0)

def fV (x y : ℤ) (e : ℕ) : ZMod 2 :=
  if a + 1 ≤ e ∧ e ≤ b ∧ X e = x ∧ Y e < y then 1 else 0

def L (x y : ℤ) : ZMod 2 := ∑ j ∈ Ico a (b + 1), Lt X Y a b x y j

def R (x y : ℤ) : ZMod 2 := ∑ j ∈ Ico a (b + 1), Rt X Y a b x y j

def cl (x : ℤ) : ZMod 2 :=
  if (X a + X (a + 1) < 2 * x ∧ 2 * x < X b + X (b + 1)) ∨
      (X b + X (b + 1) < 2 * x ∧ 2 * x < X a + X (a + 1)) then 1 else 0

def G (x y : ℤ) : ZMod 2 := L X Y a b x y + cl X a b x

theorem LR_term (n : ℕ) (hadj : Adj X Y n) (hbn : b < n)
    (ha : Y (a + 1) = Y a) (hb : Y (b + 1) = Y b) (x y : ℤ) (hq : OffV X Y a b x y)
    (j : ℕ) (hj : j ∈ Ico a (b + 1)) :
    Lt X Y a b x y j + Rt X Y a b x y j = fV X Y a b x y j + fV X Y a b x y (j + 1) := by
  rw [Finset.mem_Ico] at hj
  have h1 := hadj j (by omega)
  have hq1 : ¬ (a + 1 ≤ j ∧ j ≤ b ∧ X j = x ∧ Y j = y) :=
    fun h => hq j h.1 h.2.1 ⟨h.2.2.1, h.2.2.2⟩
  have hq2 : ¬ (a + 1 ≤ j + 1 ∧ j + 1 ≤ b ∧ X (j + 1) = x ∧ Y (j + 1) = y) :=
    fun h => hq (j + 1) h.1 h.2.1 ⟨h.2.2.1, h.2.2.2⟩
  unfold Lt Rt fV
  rcases h1 with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · have e : (X (j + 1) = X j - 1) ↔ False := iff_false_intro (by omega)
    simp only [e, false_and, and_false, ↓reduceIte, add_zero]
    clear hq hq1 hq2 hadj
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  · have e : (X (j + 1) = X j + 1) ↔ False := iff_false_intro (by omega)
    simp only [e, false_and, and_false, ↓reduceIte, zero_add]
    clear hq hq1 hq2 hadj
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  · have e : (Y (j + 1) = Y j) ↔ False := iff_false_intro (by omega)
    have hja : j ≠ a := fun h => by rw [h] at hy; omega
    have hjb : j ≠ b := fun h => by rw [h] at hy; omega
    simp only [e, false_and, ↓reduceIte, add_zero]
    clear hq hadj
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  · have e : (Y (j + 1) = Y j) ↔ False := iff_false_intro (by omega)
    have hja : j ≠ a := fun h => by rw [h] at hy; omega
    have hjb : j ≠ b := fun h => by rw [h] at hy; omega
    simp only [e, false_and, ↓reduceIte, add_zero]
    clear hq hadj
    split_ifs <;> first | rfl | decide | (exfalso; omega)

theorem L_eq_R (n : ℕ) (hadj : Adj X Y n) (hbn : b < n) (hab : a < b)
    (ha : Y (a + 1) = Y a) (hb : Y (b + 1) = Y b) (x y : ℤ) (hq : OffV X Y a b x y) :
    L X Y a b x y = R X Y a b x y := by
  have hsum : L X Y a b x y + R X Y a b x y = 0 := by
    unfold L R
    rw [← Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun j hj => LR_term X Y a b n hadj hbn ha hb x y hq j hj),
      tele (fV X Y a b x y) a (b + 1) (by omega)]
    unfold fV
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  calc L X Y a b x y = L X Y a b x y + (L X Y a b x y + R X Y a b x y) := by
        rw [hsum, add_zero]
    _ = R X Y a b x y := by rw [← add_assoc, zmod2_add_self, zero_add]

theorem hor_term (n : ℕ) (hadj : Adj X Y n) (hbn : b < n) (hab : a < b) (x y : ℤ)
    (j : ℕ) (hj : j ∈ Ico a (b + 1)) :
    Lt X Y a b (x + 1) y j + Rt X Y a b x y j =
      (if j = a then
        (if Y (j + 1) = Y j ∧ X j + X (j + 1) = 2 * x + 1 ∧ Y j < y then 1 else 0) else 0) +
      (if j = b then
        (if Y (j + 1) = Y j ∧ X j + X (j + 1) = 2 * x + 1 ∧ Y j < y then 1 else 0) else 0) := by
  rw [Finset.mem_Ico] at hj
  have h1 := hadj j (by omega)
  unfold Lt Rt
  rcases h1 with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · have e : (X (j + 1) = X j - 1) ↔ False := iff_false_intro (by omega)
    simp only [e, false_and, and_false, ↓reduceIte, add_zero]
    clear hadj
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  · have e : (X (j + 1) = X j + 1) ↔ False := iff_false_intro (by omega)
    simp only [e, false_and, and_false, ↓reduceIte, zero_add]
    clear hadj
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  · have e : (Y (j + 1) = Y j) ↔ False := iff_false_intro (by omega)
    simp only [e, false_and, ↓reduceIte, add_zero]
    split_ifs <;> rfl
  · have e : (Y (j + 1) = Y j) ↔ False := iff_false_intro (by omega)
    simp only [e, false_and, ↓reduceIte, add_zero]
    split_ifs <;> rfl

theorem G_hor (n : ℕ) (hadj : Adj X Y n) (hbn : b < n) (hab : a < b)
    (ha : Y (a + 1) = Y a) (hb : Y (b + 1) = Y b)
    (x y : ℤ) (hq : OffV X Y a b x y) :
    G X Y a b (x + 1) y = G X Y a b x y +
      ((if X a + X (a + 1) = 2 * x + 1 ∧ y ≤ Y a then 1 else 0) +
      (if X b + X (b + 1) = 2 * x + 1 ∧ y ≤ Y b then 1 else 0)) := by
  have h1 : L X Y a b (x + 1) y + R X Y a b x y =
      (if Y (a + 1) = Y a ∧ X a + X (a + 1) = 2 * x + 1 ∧ Y a < y then 1 else 0) +
      (if Y (b + 1) = Y b ∧ X b + X (b + 1) = 2 * x + 1 ∧ Y b < y then 1 else 0) := by
    unfold L R
    rw [← Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun j hj => hor_term X Y a b n hadj hbn hab x y j hj),
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos (Finset.mem_Ico.2 ⟨le_refl a, by omega⟩),
      if_pos (Finset.mem_Ico.2 ⟨by omega, by omega⟩)]
  have h2 := L_eq_R X Y a b n hadj hbn hab ha hb x y hq
  have hpa := hadj a (by omega)
  have hpb := hadj b hbn
  have h3 : cl X a b (x + 1) + cl X a b x =
      (if X a + X (a + 1) = 2 * x + 1 then 1 else 0) +
      (if X b + X (b + 1) = 2 * x + 1 then 1 else 0) := by
    unfold cl
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  have h4 : (if Y (a + 1) = Y a ∧ X a + X (a + 1) = 2 * x + 1 ∧ Y a < y then (1 : ZMod 2)
        else 0) +
      (if Y (b + 1) = Y b ∧ X b + X (b + 1) = 2 * x + 1 ∧ Y b < y then 1 else 0) +
      ((if X a + X (a + 1) = 2 * x + 1 then 1 else 0) +
      (if X b + X (b + 1) = 2 * x + 1 then 1 else 0)) =
      (if X a + X (a + 1) = 2 * x + 1 ∧ y ≤ Y a then 1 else 0) +
      (if X b + X (b + 1) = 2 * x + 1 ∧ y ≤ Y b then 1 else 0) := by
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  unfold G
  rw [← h4, ← h1, ← h3, h2]
  generalize L X Y a b (x + 1) y = u
  generalize R X Y a b x y = v
  generalize cl X a b (x + 1) = c1
  generalize cl X a b x = c0
  revert u v c1 c0
  decide

theorem L_vert (x y : ℤ) (hq : OffV X Y a b x y) :
    L X Y a b x (y + 1) = L X Y a b x y := by
  unfold L
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Ico] at hj
  have hq1 : ¬ (a + 1 ≤ j ∧ j ≤ b ∧ X j = x ∧ Y j = y) :=
    fun h => hq j h.1 h.2.1 ⟨h.2.2.1, h.2.2.2⟩
  have hq2 : ¬ (a + 1 ≤ j + 1 ∧ j + 1 ≤ b ∧ X (j + 1) = x ∧ Y (j + 1) = y) :=
    fun h => hq (j + 1) h.1 h.2.1 ⟨h.2.2.1, h.2.2.2⟩
  unfold Lt
  split_ifs <;> first | rfl | decide | (exfalso; omega)

theorem G_vert (x y : ℤ) (hq : OffV X Y a b x y) :
    G X Y a b x (y + 1) = G X Y a b x y := by
  unfold G
  rw [L_vert X Y a b x y hq]

/-- South-visible horizontal edge (`MW17.Visible` in coordinates). -/
def Vis (n j : ℕ) : Prop :=
  j < n ∧ Y (j + 1) = Y j ∧ ∀ k, k < n → k ≠ j →
    ¬ (X k + X (k + 1) = X j + X (j + 1) ∧ Y k + Y (k + 1) ≤ Y j + Y (j + 1))

/-- **KEY.** Of two south-visible horizontal edges in different columns, the later one points
away from the earlier one. -/
theorem key (n : ℕ) (hadj : Adj X Y n)
    (hinj : ∀ i j, i ≤ n → j ≤ n → X i = X j → Y i = Y j → i = j)
    (htop : ∀ k, k < n → Y k < Y n)
    (hab : a < b) (hva : Vis X Y n a) (hvb : Vis X Y n b)
    (hcol : X a + X (a + 1) ≠ X b + X (b + 1)) :
    0 < (X (b + 1) - X b) * ((X b + X (b + 1)) - (X a + X (a + 1))) := by
  obtain ⟨hbn, hb, hvb'⟩ := hvb
  obtain ⟨han, ha, hva'⟩ := hva
  by_contra hneg
  have offV : ∀ j, b < j → j ≤ n → OffV X Y a b (X j) (Y j) := by
    intro j hj hjn k hk1 hk2 hk
    have := hinj k j (by omega) hjn hk.1 hk.2
    omega
  have step : ∀ j, b < j → j < n →
      G X Y a b (X (j + 1)) (Y (j + 1)) = G X Y a b (X j) (Y j) := by
    intro j hj hjn
    rcases hadj j hjn with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
    · have hA : ¬ (X a + X (a + 1) = 2 * X j + 1 ∧ Y j ≤ Y a) := by
        rintro ⟨h1, h2⟩
        exact hva' j hjn (by omega) ⟨by omega, by omega⟩
      have hB : ¬ (X b + X (b + 1) = 2 * X j + 1 ∧ Y j ≤ Y b) := by
        rintro ⟨h1, h2⟩
        exact hvb' j hjn (by omega) ⟨by omega, by omega⟩
      rw [hx, hy, G_hor X Y a b n hadj hbn hab ha hb (X j) (Y j) (offV j hj hjn.le),
        if_neg hA, if_neg hB, add_zero, add_zero]
    · have hA : ¬ (X a + X (a + 1) = 2 * X (j + 1) + 1 ∧ Y (j + 1) ≤ Y a) := by
        rintro ⟨h1, h2⟩
        exact hva' j hjn (by omega) ⟨by omega, by omega⟩
      have hB : ¬ (X b + X (b + 1) = 2 * X (j + 1) + 1 ∧ Y (j + 1) ≤ Y b) := by
        rintro ⟨h1, h2⟩
        exact hvb' j hjn (by omega) ⟨by omega, by omega⟩
      have e1 : X j = X (j + 1) + 1 := by omega
      rw [e1, ← hy, G_hor X Y a b n hadj hbn hab ha hb (X (j + 1)) (Y (j + 1))
        (offV (j + 1) (by omega) (by omega)), if_neg hA, if_neg hB, add_zero, add_zero]
    · rw [hx, hy, G_vert X Y a b (X j) (Y j) (offV j hj hjn.le)]
    · have h' := offV (j + 1) (by omega) (by omega)
      rw [hx] at h'
      rw [hx, show Y j = Y (j + 1) + 1 by omega, G_vert X Y a b (X j) (Y (j + 1)) h']
  have chain : ∀ t, b + 1 + t ≤ n →
      G X Y a b (X (b + 1 + t)) (Y (b + 1 + t)) = G X Y a b (X (b + 1)) (Y (b + 1)) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro h
      rw [show b + 1 + (t + 1) = (b + 1 + t) + 1 by omega,
        step (b + 1 + t) (by omega) (by omega), ih (by omega)]
  have hGn : G X Y a b (X n) (Y n) = G X Y a b (X (b + 1)) (Y (b + 1)) := by
    have h := chain (n - (b + 1)) (by omega)
    rwa [show b + 1 + (n - (b + 1)) = n by omega] at h
  have bound : ∀ k, k ≤ n → X k ≤ X 0 + k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro h
      have h1 := hadj k (by omega)
      have h2 := ih (by omega)
      omega
  have row : ∀ t : ℕ, G X Y a b (X n + t) (Y n) = G X Y a b (X n) (Y n) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hoff : OffV X Y a b (X n + t) (Y n) := by
        intro k hk1 hk2 hk
        have := htop k (by omega)
        omega
      have hA : ¬ (X a + X (a + 1) = 2 * (X n + t) + 1 ∧ Y n ≤ Y a) := by
        have := htop a (by omega); omega
      have hB : ¬ (X b + X (b + 1) = 2 * (X n + t) + 1 ∧ Y n ≤ Y b) := by
        have := htop b hbn; omega
      rw [show X n + ((t + 1 : ℕ) : ℤ) = (X n + t) + 1 by omega,
        G_hor X Y a b n hadj hbn hab ha hb (X n + t) (Y n) hoff, if_neg hA, if_neg hB,
        add_zero, add_zero, ih]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, X 0 + b + 2 ≤ X n + t :=
    ⟨(X 0 + b + 2 - X n).toNat, by have := Int.self_le_toNat (X 0 + b + 2 - X n); omega⟩
  have top0 : G X Y a b (X n) (Y n) = 0 := by
    rw [← row t]
    have hL : L X Y a b (X n + t) (Y n) = 0 := by
      unfold L
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Ico] at hj
      have h1 := bound j (by omega)
      have h2 := bound (j + 1) (by omega)
      unfold Lt
      split_ifs <;> first | rfl | decide | (exfalso; omega)
    have hcl : cl X a b (X n + t) = 0 := by
      have h1 := bound a (by omega)
      have h2 := bound (a + 1) (by omega)
      have h3 := bound b (by omega)
      have h4 := bound (b + 1) (by omega)
      unfold cl
      split_ifs <;> first | rfl | (exfalso; omega)
    unfold G
    rw [hL, hcl, add_zero]
  have bot1 : G X Y a b (X (b + 1)) (Y (b + 1)) = 1 := by
    have hpa := hadj a han
    rcases hadj b hbn with ⟨_, hx | hx⟩ | ⟨hx, hy | hy⟩
    · have hlt : X b + X (b + 1) < X a + X (a + 1) := by
        by_contra hc
        apply hneg
        rw [show X (b + 1) - X b = 1 by omega, one_mul]
        omega
      have hL : L X Y a b (X (b + 1)) (Y (b + 1)) = 0 := by
        unfold L
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_Ico] at hj
        rcases eq_or_ne j b with rfl | hjb
        · unfold Lt
          split_ifs <;> first | rfl | decide | (exfalso; omega)
        · have hv := hvb' j (by omega) hjb
          unfold Lt
          split_ifs <;> first | rfl | decide | (exfalso; exact hv ⟨by omega, by omega⟩)
      have hcl : cl X a b (X (b + 1)) = 1 := by
        unfold cl
        rw [if_pos (Or.inr ⟨by omega, by omega⟩)]
      unfold G
      rw [hL, hcl, zero_add]
    · have hgt : X a + X (a + 1) < X b + X (b + 1) := by
        by_contra hc
        apply hneg
        rw [show X (b + 1) - X b = -1 by omega, neg_one_mul]
        omega
      have hR : R X Y a b (X (b + 1)) (Y (b + 1)) = 0 := by
        unfold R
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_Ico] at hj
        rcases eq_or_ne j b with rfl | hjb
        · unfold Rt
          split_ifs <;> first | rfl | decide | (exfalso; omega)
        · have hv := hvb' j (by omega) hjb
          unfold Rt
          split_ifs <;> first | rfl | decide | (exfalso; exact hv ⟨by omega, by omega⟩)
      have hLR := L_eq_R X Y a b n hadj hbn hab ha hb (X (b + 1)) (Y (b + 1))
        (offV (b + 1) (by omega) (by omega))
      have hcl : cl X a b (X (b + 1)) = 1 := by
        unfold cl
        rw [if_pos (Or.inl ⟨by omega, by omega⟩)]
      unfold G
      rw [hLR, hR, hcl, zero_add]
    · exfalso; omega
    · exfalso; omega
  rw [hGn, bot1] at top0
  exact absurd top0 (by decide)

/-! ## Lowest crossings and their order -/

/-- Edge `j` crosses the doubled column `c2`. -/
def Cross (n : ℕ) (c2 : ℤ) (j : ℕ) : Prop := j < n ∧ X j + X (j + 1) = c2

/-- Edge `j` is a lowest crossing of the doubled column `c2`. -/
def Lowest (n : ℕ) (c2 : ℤ) (j : ℕ) : Prop :=
  Cross X n c2 j ∧ ∀ k, Cross X n c2 k → Y j + Y (j + 1) ≤ Y k + Y (k + 1)



theorem lowest_vis (n : ℕ) (hadj : Adj X Y n)
    (hinj : ∀ i j, i ≤ n → j ≤ n → X i = X j → Y i = Y j → i = j)
    (c : ℤ) (j : ℕ) (hj : Lowest X Y n (2 * c + 1) j) : Vis X Y n j := by
  obtain ⟨⟨hjn, hjx⟩, hmin⟩ := hj
  have hjh := hadj j hjn
  have hy : Y (j + 1) = Y j := by
    rcases hjh with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exfalso; omega
  refine ⟨hjn, hy, fun k hk hkj hc => ?_⟩
  obtain ⟨h1, h2⟩ := hc
  have h3 := hmin k ⟨hk, h1.trans hjx⟩
  have hkh := hadj k hk
  have hky : Y (k + 1) = Y k := by
    rcases hkh with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exfalso; omega
  have hYk : Y k = Y j := by omega
  by_cases hxe : X k = X j
  · exact hkj (hinj k j (by omega) (by omega) hxe hYk)
  · have e1 : X k = X (j + 1) := by omega
    have e2 : X (k + 1) = X j := by omega
    have k1 := hinj k (j + 1) (by omega) (by omega) e1 (by omega)
    have k2 := hinj (k + 1) j (by omega) (by omega) e2 (by omega)
    omega



theorem dir_pm (n : ℕ) (hadj : Adj X Y n) (j : ℕ) (hj : Vis X Y n j) :
    X (j + 1) - X j = 1 ∨ X (j + 1) - X j = -1 := by
  rcases hadj j hj.1 with ⟨_, h | h⟩ | ⟨_, h | h⟩
  · left; omega
  · right; omega
  · exfalso; have := hj.2.1; omega
  · exfalso; have := hj.2.1; omega

/-- A visible edge strictly beyond `v` in `v`'s direction comes later and points the same way. -/
theorem after_visible (n : ℕ) (hadj : Adj X Y n)
    (hinj : ∀ i j, i ≤ n → j ≤ n → X i = X j → Y i = Y j → i = j)
    (htop : ∀ k, k < n → Y k < Y n) (v f : ℕ) (hv : Vis X Y n v) (hf : Vis X Y n f)
    (hcol : 0 < (X (v + 1) - X v) * ((X f + X (f + 1)) - (X v + X (v + 1)))) :
    v < f ∧ X (f + 1) - X f = X (v + 1) - X v := by
  have hne : X f + X (f + 1) ≠ X v + X (v + 1) := by
    intro h; rw [h, sub_self, mul_zero] at hcol; exact lt_irrefl 0 hcol
  have hdv := dir_pm X Y n hadj v hv
  have hdf := dir_pm X Y n hadj f hf
  rcases lt_trichotomy f v with hlt | heq | hgt
  · exfalso
    have hk := key X Y f v n hadj hinj htop hlt hf hv hne
    rcases hdv with h | h <;> rw [h] at hk hcol <;> linarith
  · exfalso; subst heq; exact hne rfl
  · have hk := key X Y v f n hadj hinj htop hgt hv hf (Ne.symm hne)
    refine ⟨hgt, ?_⟩
    rcases hdv with h | h <;> rcases hdf with h' | h' <;> rw [h] at hcol <;> rw [h'] at hk <;>
      first | exact h'.trans h.symm | (exfalso; linarith)





end MW17.RepKey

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



theorem chain (P : TypedPath d law) : P.nodes.IsChain (PositiveRouteStep law) :=
  P.simple.2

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
import Tile.ATAM.Paths.Typed
import Definitions.Def_Tile_ATAM_SingletonRoot_r3
-/
/- Source Tile.ATAM.Paths.Anchored; source SHA256 552d216129ca5b64a0df82bda69d3880a11b1fbb9b355d622dc71806b0a79870 -/
section
set_option autoImplicit false


/-!
# Anchored typed paths: replay and ancestry

Plan §7.3 ("Anchoring and seeded replay") and §7.10 row `ATAM/Paths/Anchored`.

A typed path `P` is *anchored at a legal state `α` through `parent`* when every node of
`P` uses an inventory tile and is vacant in `α`, the node `parent` is occupied in `α` with
its exact tile, and there is an oriented positive core bond from `parent` to the first
node of `P`.  "Seed-anchored" means anchored at `S.seedState`.

* **PATH2** (`anchored_placementRun`): at temperature one an anchored path is an exact
  chronological `PlacementRun` from `α` with placement list `P`, and the result is
  `α ∪ asm P`: every node of `P` is placed with its tile, every other cell is unchanged.
  Ray version (`anchored_omegaRun`): an anchored ray gives a genuine omega assembly
  sequence from `α` whose limit is exactly `α ∪ ray`.
* **PATH4** (`produced_existsAnchoredPath`): at temperature one, every tile `(v, t)` of a
  finitely or omega produced state `β` with `v` outside the seed support ends a
  seed-anchored typed path all of whose nodes are tiles of `β`.  Construction: take the
  simple binding-graph path from a seed cell to `v` (`Produces.seedBondPath`) and keep the
  part after its last seed vertex, reading tiles from `β`.  The resulting chronology is a
  new seeded replay, not the original birth order (P r01 R9/R10 adapter).

## Exported declarations (plan §7.10 row `ATAM/Paths/Anchored`)

* `Tile.ATAM.Paths.Anchored`, `Tile.ATAM.Paths.SeedAnchored`, `Tile.ATAM.Paths.Anchored.take`
  — anchoring at a state, and its preservation by nonempty prefixes [PATH2, PATH6 adapter].
* `Tile.ATAM.Paths.anchored_placementRun` — PATH2, finite form.
* `Tile.ATAM.Paths.RayAnchored`, `Tile.ATAM.Paths.anchored_omegaRun` — PATH2, ray form.
* `Tile.ATAM.Paths.produced_existsAnchoredPath` — PATH4.
* `Tile.ATAM.Paths.exists_anchored_of_walk` — PATH4 walk-level extraction.
* Non-vacuity examples in `Tile.ATAM.Paths.Example`: `lineSystem` (dimension one, one
  tile type whose two faces carry one strength-one glue, singleton seed at `0`,
  temperature one), the anchored path `twoPath` (cells 1, 2), the anchored ray `ray`
  (cells 1, 2, 3, …), PATH2 applied to both and PATH4 applied to the PATH2 result.
-/

namespace Tile
namespace ATAM
namespace Paths

open Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- `P` is anchored at the legal state `α` through the node `parent`: inventory nodes,
vacant in `α`, `parent` occupied in `α` with its tile, and a positive core bond from
`parent` to the first node of `P`. -/
structure Anchored (S : System d Label) (α : S.State) (parent : Node d (GluePort Label))
    (P : TypedPath d S.glue.interactionLaw) : Prop where
  parent_occupied : α.1 parent.1 = some parent.2
  parent_step : PositiveRouteStep S.glue.interactionLaw parent P.head
  inventory : ∀ n ∈ P.nodes, n.2 ∈ S.tileSet
  vacant : ∀ n ∈ P.nodes, Configuration.Vacant α.1 n.1





/-! ## PATH2: finite anchored replay -/



/-! ## PATH2: anchored rays and omega replay -/



namespace RayAnchored















end RayAnchored



/-! ## PATH4: ancestry extraction -/







/-! ## Non-vacuity: a one-dimensional line system -/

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

/-- A position is vacant in `asm w` iff it is not a position of `w`. -/
theorem asm_eq_none_iff (w : TypedWord d PortState) (p : Position d) :
    asm w p = none ↔ p ∉ positions w := by
  induction w with
  | nil => simp
  | cons n w ih =>
      rw [asm_cons, positions_cons, List.mem_cons]
      by_cases hp : p = n.1
      · subst hp
        simp
      · rw [Configuration.place_of_ne _ _ hp, ih]
        simp [hp]

/-- A value of `asm w` is a node of `w`. -/
theorem mem_of_asm_eq_some {w : TypedWord d PortState} {p : Position d}
    {t : TileType d PortState} (h : asm w p = some t) : (p, t) ∈ w := by
  induction w with
  | nil => simp at h
  | cons n w ih =>
      rw [asm_cons] at h
      by_cases hp : p = n.1
      · subst hp
        rw [Configuration.place_same] at h
        cases h
        exact List.mem_cons_self
      · rw [Configuration.place_of_ne _ _ hp] at h
        exact List.mem_cons_of_mem _ (ih h)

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

/-- A node agrees with a configuration: the configuration is vacant at its position or
carries exactly its tile type there. -/
def AgreesWith (α : Configuration (Position d) (TileType d PortState))
    (n : Node d PortState) : Prop :=
  ∀ t, α n.1 = some t → t = n.2

/-- Pointwise compatibility of a word with a configuration. -/
def CompatibleWith (α : Configuration (Position d) (TileType d PortState))
    (w : TypedWord d PortState) : Prop :=
  ∀ n ∈ w, AgreesWith α n



/-- Adapter to the core relation: for a position-simple word, `Compatible α (asm w)` is
pointwise agreement. -/
theorem compatible_iff_compatibleWith {w : TypedWord d PortState}
    (hnd : (positions w).Nodup) (α : Configuration (Position d) (TileType d PortState)) :
    Configuration.Compatible α (asm w) ↔ CompatibleWith α w := by
  constructor
  · intro h n hn t ht
    exact h n.1 t n.2 ht (asm_of_mem hnd hn)
  · intro h p x y hx hy
    exact h (p, y) (mem_of_asm_eq_some hy) x hx



end TypedWord

open TypedWord

/-! ## PATH3: the scan -/

open Classical in
/-- The recorded prefix `F` of the compatible-prefix scan: the longest prefix of `w` all of
whose nodes agree with `α` (vacant, or occupied by the same type).  The scan stops before
the first occupied disagreement. -/
noncomputable def compatiblePrefix (α : Configuration (Position d) (TileType d PortState))
    (w : TypedWord d PortState) : TypedWord d PortState :=
  w.takeWhile fun n => decide (AgreesWith α n)

/-- The fresh placements `J`: the nodes of the recorded prefix that are vacant in `α`, in
order.  `J` omits the agreement nodes, which stay part of `F`. -/
noncomputable def freshPlacements (α : Configuration (Position d) (TileType d PortState))
    (w : TypedWord d PortState) : TypedWord d PortState :=
  (compatiblePrefix α w).filter fun n => (α n.1).isNone

theorem compatiblePrefix_prefix (α : Configuration (Position d) (TileType d PortState))
    (w : TypedWord d PortState) : compatiblePrefix α w <+: w :=
  List.takeWhile_prefix _

theorem takeWhile_true_of_mem (p : Node d PortState → Bool) :
    ∀ (w : TypedWord d PortState) {n : Node d PortState}, n ∈ w.takeWhile p → p n = true
  | [], _, hn => by simp at hn
  | a :: w, n, hn => by
      by_cases ha : p a = true
      · rw [List.takeWhile_cons_of_pos ha, List.mem_cons] at hn
        rcases hn with rfl | hn
        · exact ha
        · exact takeWhile_true_of_mem p w hn
      · rw [List.takeWhile_cons_of_neg ha] at hn
        simp at hn



theorem compatiblePrefix_agrees (α : Configuration (Position d) (TileType d PortState))
    (w : TypedWord d PortState) : CompatibleWith α (compatiblePrefix α w) := by
  intro n hn
  unfold compatiblePrefix at hn
  simpa using takeWhile_true_of_mem _ w hn

theorem takeWhile_next_false (p : Node d PortState → Bool) :
    ∀ (w : TypedWord d PortState) (h : (w.takeWhile p).length < w.length),
      p (w[(w.takeWhile p).length]) = false
  | [], h => absurd h (by simp)
  | a :: w, h => by
      by_cases ha : p a = true
      · have hlen : ((a :: w).takeWhile p).length = (w.takeWhile p).length + 1 := by
          simp [ha]
        have h' : (w.takeWhile p).length < w.length := by
          simp only [hlen, List.length_cons] at h
          omega
        have := takeWhile_next_false p w h'
        simp only [List.getElem_cons_succ, hlen]
        exact this
      · have hlen : ((a :: w).takeWhile p).length = 0 := by
          simp [ha]
        simp only [hlen, List.getElem_cons_zero]
        simpa using ha

/-- If the scan stops early, the next node of `w` is occupied in `α` by a different tile
type. -/
theorem compatiblePrefix_next_conflict
    (α : Configuration (Position d) (TileType d PortState)) (w : TypedWord d PortState)
    (h : (compatiblePrefix α w).length < w.length) :
    ∃ t, α (w[(compatiblePrefix α w).length]).1 = some t ∧
      t ≠ (w[(compatiblePrefix α w).length]).2 := by
  unfold compatiblePrefix at h ⊢
  have hf := @of_decide_eq_false _ (Classical.propDecidable _) (takeWhile_next_false _ w h)
  simp only [AgreesWith, not_forall] at hf
  rcases hf with ⟨t, ht, hne⟩
  exact ⟨t, ht, hne⟩

/-! ## PATH3: replay -/

variable {Label : Type*} [DecidableEq Label]

/-- The replay induction of PATH3.  Every node of `tail` agrees with `current`, and
`current` coincides with a fixed reference `α0` on the positions of `tail`.  Placing exactly
the nodes vacant in `α0` (in order) is an exact `PlacementRun` from `current`, after which
every node of `tail` is present and nothing else changed. -/
theorem scanReplay (S : System d Label) (htemperature : S.TemperatureOne)
    (α0 : RawAssembly d (GluePort Label)) :
    ∀ (tail : TypedWord d (GluePort Label)) (current : S.State)
      (parent : Node d (GluePort Label)),
      current.1 parent.1 = some parent.2 →
      (parent :: tail).IsChain (PositiveRouteStep S.glue.interactionLaw) →
      (positions tail).Nodup →
      (∀ n ∈ tail, n.2 ∈ S.tileSet) →
      CompatibleWith current.1 tail →
      (∀ n ∈ tail, current.1 n.1 = α0 n.1) →
      ∃ finish : S.State,
        S.PlacementRun current
            ((tail.filter fun n => (α0 n.1).isNone).map (System.placementOfNode S)) finish ∧
          (∀ n ∈ tail, finish.1 n.1 = some n.2) ∧
            ∀ p, p ∉ positions tail → finish.1 p = current.1 p
  | [], current, _, _, _, _, _, _, _ =>
      ⟨current, by simpa using System.PlacementRun.nil current, by simp, fun _ _ => rfl⟩
  | child :: rest, current, parent, hparent, hchain, hnodup, hinv, hagree, hcur => by
      rw [List.isChain_cons_cons] at hchain
      rw [positions_cons, List.nodup_cons] at hnodup
      have hrestne : ∀ n ∈ rest, n.1 ≠ child.1 := by
        intro n hn heq
        exact hnodup.1 (heq ▸ mem_positions.mpr ⟨n, hn, rfl⟩)
      have hrestinv : ∀ n ∈ rest, n.2 ∈ S.tileSet :=
        fun n hn => hinv n (List.mem_cons_of_mem _ hn)
      cases hα0 : α0 child.1 with
      | none =>
          have hvac : Configuration.Vacant current.1 child.1 := by
            unfold Configuration.Vacant
            rw [hcur child List.mem_cons_self, hα0]
          have hattach : S.CanAttach current child.1 child.2 :=
            System.CanAttach.of_positiveRouteStep S htemperature current hparent
              (hinv child List.mem_cons_self) hvac hchain.1
          let next := S.attachState current child.1 child.2 hattach
          have hnext : ∀ p, p ≠ child.1 → next.1 p = current.1 p := by
            intro p hp
            change (S.attachState current child.1 child.2 hattach).1 p = _
            rw [S.attachState_val]
            exact Configuration.place_of_ne _ _ hp
          have hnextchild : next.1 child.1 = some child.2 := by
            change (S.attachState current child.1 child.2 hattach).1 _ = _
            rw [S.attachState_val]
            exact Configuration.place_same _ _ _
          rcases scanReplay S htemperature α0 rest next child hnextchild hchain.2 hnodup.2
              hrestinv
              (fun n hn t ht => hagree n (List.mem_cons_of_mem _ hn) t
                (by rw [← hnext n.1 (hrestne n hn)]; exact ht))
              (fun n hn => by
                rw [hnext n.1 (hrestne n hn)]
                exact hcur n (List.mem_cons_of_mem _ hn)) with
            ⟨finish, hrun, hplaced, hoff⟩
          refine ⟨finish, ?_, ?_, ?_⟩
          · have hf : ((child :: rest).filter fun n => (α0 n.1).isNone) =
                child :: rest.filter fun n => (α0 n.1).isNone := by
              simp [hα0]
            rw [hf, List.map_cons]
            exact System.PlacementRun.cons hattach hrun
          · intro n hn
            rcases List.mem_cons.mp hn with rfl | hn
            · exact (hrun.toFiniteProduces S).isSubconfiguration S _ _ hnextchild
            · exact hplaced n hn
          · intro p hp
            rw [positions_cons, List.mem_cons, not_or] at hp
            rw [hoff p hp.2, hnext p hp.1]
      | some t =>
          have hcurchild : current.1 child.1 = some child.2 := by
            have ht : current.1 child.1 = some t := by
              rw [hcur child List.mem_cons_self, hα0]
            rw [← hagree child List.mem_cons_self t ht]
            exact ht
          rcases scanReplay S htemperature α0 rest current child hcurchild hchain.2 hnodup.2
              hrestinv (fun n hn => hagree n (List.mem_cons_of_mem _ hn))
              (fun n hn => hcur n (List.mem_cons_of_mem _ hn)) with
            ⟨finish, hrun, hplaced, hoff⟩
          refine ⟨finish, ?_, ?_, ?_⟩
          · have hf : ((child :: rest).filter fun n => (α0 n.1).isNone) =
                rest.filter fun n => (α0 n.1).isNone := by
              simp [hα0]
            rw [hf]
            exact hrun
          · intro n hn
            rcases List.mem_cons.mp hn with rfl | hn
            · rw [hoff n.1 hnodup.1]
              exact hcurchild
            · exact hplaced n hn
          · intro p hp
            rw [positions_cons, List.mem_cons, not_or] at hp
            exact hoff p hp.2

/-- **PATH3 (compatible-prefix replay).**  At temperature one, let `α` be a legal state,
`E` a typed path (nonempty, position-simple, positive) with inventory tiles, and `parent` a
node occupied in `α` with a positive bond to `E₀`.  Let `F = compatiblePrefix α E` (the
recorded prefix) and `J = freshPlacements α E` (its nodes vacant in `α`).  Then

1. `F` is a prefix of `E`, every node of `F` agrees with `α`, and the nodes of `F` not in
   `J` are exactly occupied in `α` with their own type;
2. there is a legal `β` with an exact `PlacementRun α J β` (so `α` finitely produces `β`);
3. `β = α ∪ asm F` as the core compatible join, and every node of `F` occurs in `β`;
4. if `F ≠ E` (i.e. `|F| < |E|`), the next node `E[|F|]` sits at a position occupied in
   `α` by a different tile type;
5. whatever produces `α` (finitely or by an omega sequence) also produces `β`. -/
theorem compatiblePrefix_replay (S : System d Label) (htemperature : S.TemperatureOne)
    (α : S.State) (parent : Node d (GluePort Label))
    (E : TypedPath d S.glue.interactionLaw)
    (hparent : α.1 parent.1 = some parent.2)
    (hstep : PositiveRouteStep S.glue.interactionLaw parent E.head)
    (hinv : ∀ n ∈ E.nodes, n.2 ∈ S.tileSet) :
    compatiblePrefix α.1 E.nodes <+: E.nodes ∧
      CompatibleWith α.1 (compatiblePrefix α.1 E.nodes) ∧
      (∀ n ∈ compatiblePrefix α.1 E.nodes, n ∉ freshPlacements α.1 E.nodes →
          α.1 n.1 = some n.2) ∧
      (∀ n ∈ freshPlacements α.1 E.nodes, Configuration.Vacant α.1 n.1) ∧
      ∃ β : S.State,
        S.PlacementRun α ((freshPlacements α.1 E.nodes).map (System.placementOfNode S)) β ∧
          S.FiniteProduces α β ∧
          (∃ hc : Configuration.Compatible α.1 (asm (compatiblePrefix α.1 E.nodes)),
            β.1 = Configuration.join α.1 (asm (compatiblePrefix α.1 E.nodes)) hc) ∧
          (∀ n ∈ compatiblePrefix α.1 E.nodes, β.1 n.1 = some n.2) ∧
          (∀ h : (compatiblePrefix α.1 E.nodes).length < E.nodes.length,
            ∃ t, α.1 (E.nodes[(compatiblePrefix α.1 E.nodes).length]).1 = some t ∧
              t ≠ (E.nodes[(compatiblePrefix α.1 E.nodes).length]).2) ∧
          ∀ γ : S.State, S.Produces γ α → S.Produces γ β := by
  set F := compatiblePrefix α.1 E.nodes with hFdef
  have hpre : F <+: E.nodes := compatiblePrefix_prefix _ _
  have hagree : CompatibleWith α.1 F := compatiblePrefix_agrees _ _
  have htake : F = E.nodes.take F.length := List.prefix_iff_eq_take.mp hpre
  have hsimpleF : SimplePositive S.glue.interactionLaw F := by
    rw [htake]
    exact E.simple.take _
  have hchainE : (parent :: E.nodes).IsChain (PositiveRouteStep S.glue.interactionLaw) := by
    rw [List.isChain_cons]
    refine ⟨?_, E.chain⟩
    intro y hy
    rw [List.head?_eq_head E.ne_nil, Option.mem_some_iff] at hy
    subst y
    exact hstep
  have hchainF : (parent :: F).IsChain (PositiveRouteStep S.glue.interactionLaw) := by
    have : parent :: F = (parent :: E.nodes).take (F.length + 1) := by
      rw [List.take_succ_cons, ← htake]
    rw [this]
    exact hchainE.take _
  have hinvF : ∀ n ∈ F, n.2 ∈ S.tileSet := fun n hn => hinv n (hpre.subset hn)
  rcases scanReplay S htemperature α.1 F α parent hparent hchainF hsimpleF.1 hinvF hagree
      (fun _ _ => rfl) with ⟨β, hrun, hplaced, hoff⟩
  have hcompat : Configuration.Compatible α.1 (asm F) :=
    (compatible_iff_compatibleWith hsimpleF.1 α.1).mpr hagree
  refine ⟨hpre, hagree, ?_, ?_, β, hrun, hrun.toFiniteProduces S, ⟨hcompat, ?_⟩, hplaced,
    compatiblePrefix_next_conflict α.1 E.nodes, ?_⟩
  · intro n hn hnJ
    have hnot : (α.1 n.1).isNone = false := by
      by_contra hc
      exact hnJ (List.mem_filter.mpr ⟨hn, by simpa using hc⟩)
    cases hαn : α.1 n.1 with
    | none => simp [hαn] at hnot
    | some t => rw [← hagree n hn t hαn]
  · intro n hn
    have := (List.mem_filter.mp hn).2
    unfold Configuration.Vacant
    simpa using this
  · funext p
    by_cases hp : p ∈ positions F
    · rcases mem_positions.mp hp with ⟨n, hn, rfl⟩
      rw [hplaced n hn]
      unfold Configuration.join
      cases hαn : α.1 n.1 with
      | none => simp [asm_of_mem hsimpleF.1 hn]
      | some t => simp [hagree n hn t hαn]
    · rw [hoff p hp]
      unfold Configuration.join
      cases hαp : α.1 p with
      | none => simp [(asm_eq_none_iff F p).mpr hp]
      | some t => rfl
  · intro γ hγ
    exact System.Produces.trans S hγ (System.FiniteProduces.toProduces S
      (hrun.toFiniteProduces S))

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

/-- Depth of a glue with doubled abscissa `x`: the `t` with `λ^ε_t` through it. -/
def depthAt (x2 : ℤ) (e : Side) (x : ℤ) : ℕ := (sign e * (x - x2) / 2 + 1).toNat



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
theorem yOn_eq_top {P : List (PTile Label)} {x2 : ℤ} (h : ¬ ∃ i, VisibleGlueOn P x2 i) :
    yOn P x2 = ⊤ := by
  rw [yOn, dif_neg h]

omit [DecidableEq Label] in
theorem yOn_ne_top_iff {P : List (PTile Label)} {x2 : ℤ} :
    yOn P x2 ≠ ⊤ ↔ ∃ i, VisibleGlueOn P x2 i := by
  constructor
  · intro h
    by_contra hn
    exact h (yOn_eq_top hn)
  · rintro ⟨i, hi⟩
    rw [yOn_eq hi]
    exact WithTop.coe_ne_top

omit [DecidableEq Label] in
theorem y_one (x2 : ℤ) (P : List (PTile Label)) : y x2 P 1 = yOn P x2 := by
  simp [y, lam2_one]

/-! ## Key -/

/-- Coding of the orientation entry: `plus` (earlier) above `minus`. -/
def code : Side → WithTop ℤ
  | .plus => 1
  | .minus => 0

/-- `key(P) = (y_1(P), ε(P), y_2(P), …, y_w(P))`. -/
noncomputable def key (x2 : ℤ) (w : ℕ) (P : List (PTile Label)) : List (WithTop ℤ) :=
  y x2 P 1 :: code (eps x2 P) :: (List.range (w - 1)).map (fun r => y x2 P (r + 2))

omit [DecidableEq Label] in
theorem key_length (x2 : ℤ) (w : ℕ) (P : List (PTile Label)) :
    (key x2 w P).length = w - 1 + 2 := by
  simp [key]

/-- `P` is strictly earlier than `Q` in the key order: lexicographic, larger entry earlier. -/
def KeyBefore (x2 : ℤ) (w : ℕ) (P Q : List (PTile Label)) : Prop :=
  List.Lex (fun a b : WithTop ℤ => b < a) (key x2 w P) (key x2 w Q)

/-- The fixed total order on paths: key order, equal keys ordered by the fixed total order
`tie` (a parameter: §1.3 only says "a fixed total order"). -/
def Before (x2 : ℤ) (w : ℕ) (tie : List (PTile Label) → List (PTile Label) → Prop)
    (P Q : List (PTile Label)) : Prop :=
  KeyBefore x2 w P Q ∨ (key x2 w P = key x2 w Q ∧ tie P Q)

/-! ## Classes -/

/-- `X ∈ [P]_t` (membership in `PU` is required separately): same orientation, same
`y_1, …, y_t`. -/
def InClass (x2 : ℤ) (P : List (PTile Label)) (t : ℕ) (X : List (PTile Label)) : Prop :=
  eps x2 X = eps x2 P ∧ ∀ s, 1 ≤ s → s ≤ t → y x2 X s = y x2 P s

omit [DecidableEq Label] in
theorem inClass_refl (x2 : ℤ) (P : List (PTile Label)) (t : ℕ) : InClass x2 P t P :=
  ⟨rfl, fun _ _ _ => rfl⟩







/-! ## Replay (§1.5) -/

open Classical in
/-- The replayed prefix `F` of `E` over `α`: the longest prefix none of whose cells holds a
different tile in `α`. -/
noncomputable def replayed (α : RawAssembly 2 (GluePort Label)) (E : List (PTile Label)) :
    List (PTile Label) :=
  E.takeWhile (fun a => decide (α a.1 = none ∨ α a.1 = some a.2))

/-- `α + asm(F)`: the cells of `α` are kept, the replayed tiles fill the others. -/
noncomputable def replayAsm (α : RawAssembly 2 (GluePort Label)) (E : List (PTile Label)) :
    RawAssembly 2 (GluePort Label) := fun p =>
  match α p with
  | some x => some x
  | none => TypedWord.asm (replayed α E) p

theorem replayed_prefix (α : RawAssembly 2 (GluePort Label)) (E : List (PTile Label)) :
    replayed α E <+: E :=
  List.takeWhile_prefix _

theorem replayed_agree (α : RawAssembly 2 (GluePort Label)) (E : List (PTile Label)) :
    ∀ a ∈ replayed α E, α a.1 = none ∨ α a.1 = some a.2 := by
  intro a ha
  have h := List.all_eq_true.mp (List.all_takeWhile (l := E)
    (p := fun a : PTile Label => decide (α a.1 = none ∨ α a.1 = some a.2))) a ha
  simpa using h

/-- The element just after `l.takeWhile p` fails `p`. -/
theorem takeWhile_stop {β : Type*} (p : β → Bool) :
    ∀ (l : List β) (h : (l.takeWhile p).length < l.length),
      p (l[(l.takeWhile p).length]'h) = false
  | [], h => by simp at h
  | a :: l, h => by
    by_cases ha : p a = true
    · have h' : (l.takeWhile p).length < l.length := by
        simpa [List.takeWhile_cons_of_pos ha] using h
      have := takeWhile_stop p l h'
      simp only [List.takeWhile_cons_of_pos ha, List.length_cons, List.getElem_cons_succ]
      exact this
    · simp only [List.takeWhile_cons_of_neg ha, List.length_nil, List.getElem_cons_zero]
      simpa using ha

/-- The replay stops at the tile after the replayed prefix: its cell holds a different tile. -/
theorem replayed_stop (α : RawAssembly 2 (GluePort Label)) (E : List (PTile Label))
    (h : (replayed α E).length < E.length) :
    ∃ t, α (E[(replayed α E).length]).1 = some t ∧ t ≠ (E[(replayed α E).length]).2 := by
  have hstop := takeWhile_stop _ E h
  simp only [decide_eq_false_iff_not, not_or] at hstop
  obtain ⟨hnone, hne⟩ := hstop
  rcases hx : α (E[(replayed α E).length]).1 with _ | t
  · exact absurd hx hnone
  · exact ⟨t, rfl, fun h' => hne (hx.trans (congrArg some h'))⟩

theorem replayAsm_extends (α : RawAssembly 2 (GluePort Label)) (E : List (PTile Label)) :
    Configuration.IsSubconfiguration α (replayAsm α E) := by
  intro p a hp
  simp [replayAsm, hp]

/-! ## MIN-DEPTH (§7) -/

namespace MinDepth

variable (S : System 2 Label) (m : ℕ+) (x2 : ℤ) (w : ℕ)
  (tie : List (PTile Label) → List (PTile Label) → Prop)
  (rec : List (PTile Label) → Side × ℕ × List (PTile Label))

/-- `Live(α)`: the h-successful paths with no conflict with `α`. -/
def Live (α : RawAssembly 2 (GluePort Label)) : Set (List (PTile Label)) :=
  {Q | HSuccessful S m Q ∧ ¬ ConflictsWith Q α}

/-- The record prefix `E = P[0..k] D°` of the chosen record. -/
def recPrefix (P : List (PTile Label)) : List (PTile Label) :=
  P.take ((rec P).2.1 + 1) ++ (rec P).2.2.dropLast

/-- The depth `t_P` of the chosen record: `λ^ε_t` is the line of glue `k`. -/
def depth (P : List (PTile Label)) : ℕ := depthAt x2 (rec P).1 (mid2 P (rec P).2.1 0)

/-- `L` is the first element of `A` in the fixed total order. -/
def IsFirst (A : Set (List (PTile Label))) (L : List (PTile Label)) : Prop :=
  L ∈ A ∧ ∀ Q ∈ A, Q ≠ L → Before x2 w tie L Q

/-- `Cand = {P' ∈ Live(α) : L ∈ [P']_{t(P')}}`. -/
def Cand (α : RawAssembly 2 (GluePort Label)) (L : List (PTile Label)) :
    Set (List (PTile Label)) :=
  {P' | P' ∈ Live S m α ∧ InClass x2 P' (depth x2 rec P') L}

open Classical in
/-- The path `P^{n+1}` chosen at a stage with assembly `α`; `none` when `Live(α)` is empty. -/
noncomputable def pick (α : RawAssembly 2 (GluePort Label)) : Option (List (PTile Label)) :=
  if h : ∃ L, IsFirst x2 w tie (Live S m α) L then
    if h' : ∃ P ∈ Cand S m x2 rec α h.choose,
        ∀ P' ∈ Cand S m x2 rec α h.choose, depth x2 rec P ≤ depth x2 rec P' then
      some h'.choose
    else none
  else none

/-- The stages `α_n` of MIN-DEPTH. -/
noncomputable def stage : ℕ → RawAssembly 2 (GluePort Label)
  | 0 => S.seed
  | n + 1 =>
    match pick S m x2 w tie rec (stage n) with
    | none => stage n
    | some P => replayAsm (stage n) (recPrefix rec P)

theorem stage_mono (n : ℕ) :
    Configuration.IsSubconfiguration (stage S m x2 w tie rec n) (stage S m x2 w tie rec (n + 1)) := by
  intro p a hp
  simp only [stage]
  cases pick S m x2 w tie rec (stage S m x2 w tie rec n) with
  | none => exact hp
  | some P => exact replayAsm_extends _ _ p a hp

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

/-- Hypotheses of the Claim U core. -/
structure UHyp (c : ℕ → MW17.Pos) (len p1 k : ℕ) (σ Xl Yl Xk Yk M : ℤ) : Prop where
  hσ : σ = 1 ∨ σ = -1
  hadj : ∀ i, i + 1 < len → Nbr (c i) (c (i + 1))
  hinj : ∀ i j, i < len → j < len → c i = c j → i = j
  hp1k : p1 < k
  hk : k + 1 < len
  hg1 : c (p1 + 1) 0 = c p1 0 + σ ∧ c (p1 + 1) 1 = c p1 1
  hgk : c (k + 1) 0 = c k 0 + σ ∧ c (k + 1) 1 = c k 1
  hXl : c p1 0 + c (p1 + 1) 0 = Xl
  hYl : c p1 1 + c (p1 + 1) 1 = Yl
  hXk : c k 0 + c (k + 1) 0 = Xk
  hYk : c k 1 + c (k + 1) 1 = Yk
  hdir : 0 < σ * (Xk - Xl)
  hvl : ∀ i, i + 1 < len → i ≠ p1 → c i 0 + c (i + 1) 0 = Xl → Yl ≤ c i 1 + c (i + 1) 1
  hvk : ∀ i, i + 1 < len → i ≠ k → c i 0 + c (i + 1) 0 = Xk → Yk ≤ c i 1 + c (i + 1) 1
  hM : ∀ i, i < len → M ≤ c i 1

variable {c : ℕ → MW17.Pos} {len p1 k : ℕ} {σ Xl Yl Xk Yk M : ℤ} {nU nD nB : ℕ}

theorem UHyp.arith (h : UHyp c len p1 k σ Xl Yl Xk Yk M) :
    Xl = 2 * c p1 0 + σ ∧ Yl = 2 * c p1 1 ∧ Xk = 2 * c k 0 + σ ∧ Yk = 2 * c k 1 ∧
      2 * M ≤ Yl ∧ 2 * M ≤ Yk ∧ Xl % 2 = 1 ∧ Xk % 2 = 1 ∧ 2 ≤ σ * (Xk - Xl) := by
  have h1 := h.hg1
  have h2 := h.hgk
  have e1 := h.hXl
  have e2 := h.hYl
  have e3 := h.hXk
  have e4 := h.hYk
  have hp := h.hp1k
  have hk := h.hk
  have m1 := h.hM p1 (by omega)
  have m2 := h.hM (p1 + 1) (by omega)
  have m3 := h.hM k (by omega)
  have m4 := h.hM (k + 1) hk
  have hd := h.hdir
  rcases h.hσ with rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem UHyp.glue_low (h : UHyp c len p1 k σ Xl Yl Xk Yk M) {i : ℕ} (hi : i + 1 < len) :
    2 * M ≤ c i 1 + c (i + 1) 1 := by
  have := h.hM i (by omega)
  have := h.hM (i + 1) hi
  omega

/-- The closed curve of Claim U, bottom row at height `2M - 1`. -/
def gam (c : ℕ → MW17.Pos) (p1 k : ℕ) (σ Xl Xk Yk M : ℤ) (nU nD nB : ℕ) : Seg :=
  (((vert Xl (2 * M - 1) 1 nU).cat (arc c (2 * p1 + 1) (2 * (k - p1) + 1))).cat
    (vert Xk (Yk - 1) (-1) nD)).cat (horiz (Xk - σ) (2 * M - 1) (-σ) nB)

theorem gam_n : (gam c p1 k σ Xl Xk Yk M nU nD nB).n = nU + (2 * (k - p1) + 1) + nD + nB := rfl

/-! ### The four pieces in coordinates -/

theorem memA (hnU : (nU : ℤ) = Yl - 2 * M + 1) {x y : ℤ}
    (hq : (vert Xl (2 * M - 1) 1 nU).Mem (x, y)) : x = Xl ∧ 2 * M - 1 ≤ y ∧ y ≤ Yl - 1 := by
  obtain ⟨i, hi, e⟩ := vert_mem.1 hq
  simp only [Prod.mk.injEq] at e
  omega

theorem memB (h : UHyp c len p1 k σ Xl Yl Xk Yk M) {x y : ℤ}
    (hq : (arc c (2 * p1 + 1) (2 * (k - p1) + 1)).Mem (x, y)) :
    (∃ i, p1 + 1 ≤ i ∧ i ≤ k ∧ x = 2 * c i 0 ∧ y = 2 * c i 1) ∨
      (∃ i, p1 ≤ i ∧ i ≤ k ∧ x = c i 0 + c (i + 1) 0 ∧ y = c i 1 + c (i + 1) 1) := by
  have hp := h.hp1k
  rcases arc_pt hq with ⟨i, h1, h2, e⟩ | ⟨i, h1, h2, e⟩ <;>
    simp only [Prod.mk.injEq] at e
  · exact Or.inl ⟨i, by omega, by omega, e.1, e.2⟩
  · exact Or.inr ⟨i, by omega, by omega, e.1, e.2⟩

theorem memC (hnD : (nD : ℤ) = Yk - 2 * M + 1) {x y : ℤ}
    (hq : (vert Xk (Yk - 1) (-1) nD).Mem (x, y)) : x = Xk ∧ 2 * M - 1 ≤ y ∧ y ≤ Yk - 1 := by
  obtain ⟨i, hi, e⟩ := vert_mem.1 hq
  simp only [Prod.mk.injEq] at e
  omega

theorem memD (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnB : (nB : ℤ) = σ * (Xk - Xl) - 1)
    {x y : ℤ} (hq : (horiz (Xk - σ) (2 * M - 1) (-σ) nB).Mem (x, y)) :
    y = 2 * M - 1 ∧ min Xl Xk < x ∧ x < max Xl Xk := by
  obtain ⟨i, hi, e⟩ := horiz_mem.1 hq
  simp only [Prod.mk.injEq] at e
  have hd := h.hdir
  rcases h.hσ with rfl | rfl <;> omega

theorem gam_low (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnU : (nU : ℤ) = Yl - 2 * M + 1)
    (hnD : (nD : ℤ) = Yk - 2 * M + 1) (hnB : (nB : ℤ) = σ * (Xk - Xl) - 1) :
    ∀ q, (gam c p1 k σ Xl Xk Yk M nU nD nB).Mem q → 2 * M - 1 ≤ q.2 := by
  rintro ⟨x, y⟩ hq
  show 2 * M - 1 ≤ y
  rcases cat4_mem.1 hq with hq | hq | hq | hq
  · exact (memA hnU hq).2.1
  · rcases memB h hq with ⟨i, h1, h2, -, rfl⟩ | ⟨i, h1, h2, -, rfl⟩
    · have := h.hM i (by have := h.hk; omega)
      omega
    · have := h.glue_low (i := i) (by have := h.hk; omega)
      omega
  · exact (memC hnD hq).2.1
  · have := (memD h hnB hq).1
    omega

/-! ### Γ is a simple closed walk -/

theorem gam_steps (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnU : (nU : ℤ) = Yl - 2 * M + 1)
    (hnD : (nD : ℤ) = Yk - 2 * M + 1) :
    (gam c p1 k σ Xl Xk Yk M nU nD nB).Steps := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -, -, -⟩ := h.arith
  have hp := h.hp1k
  have hk := h.hk
  refine cat4_steps (vert_steps _ _ _ (Or.inl rfl) _)
    (arc_steps _ _ _ fun j hj1 hj2 => h.hadj _ (by omega)) (vert_steps _ _ _ (Or.inr rfl) _)
    (horiz_steps _ _ _ (by rcases h.hσ with rfl | rfl <;> simp) _) (by simp only [arc_n]; omega)
    (by simp only [vert_n]; omega) ?_ ?_ ?_
  · simp only [vert_n, vert_f, arc_f]
    rw [dpt_of_odd (show 2 * p1 + 1 + 0 = 2 * p1 + 1 from rfl)]
    have e1 := h.hXl
    have e2 := h.hYl
    simp only [UnitStep, midP]
    omega
  · simp only [vert_f, arc_f, arc_n]
    rw [dpt_of_odd (show 2 * p1 + 1 + (2 * (k - p1) + 1 - 1) = 2 * k + 1 by omega)]
    have e1 := h.hXk
    have e2 := h.hYk
    simp only [UnitStep, midP]
    omega
  · simp only [vert_n, vert_f, horiz_f]
    rcases h.hσ with rfl | rfl <;> simp only [UnitStep] <;> omega

theorem gam_close (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnU : (nU : ℤ) = Yl - 2 * M + 1)
    (hnB : (nB : ℤ) = σ * (Xk - Xl) - 1) :
    0 < (gam c p1 k σ Xl Xk Yk M nU nD nB).n →
      UnitStep ((gam c p1 k σ Xl Xk Yk M nU nD nB).f ((gam c p1 k σ Xl Xk Yk M nU nD nB).n - 1))
        ((gam c p1 k σ Xl Xk Yk M nU nD nB).f 0) := by
  intro _
  obtain ⟨-, -, -, -, a5, -, -, -, a9⟩ := h.arith
  unfold gam
  rw [cat4_f_last (by simp only [horiz_n]; omega), cat4_f_A (by simp only [vert_n]; omega)]
  simp only [horiz_n, horiz_f, vert_f]
  rcases h.hσ with rfl | rfl <;> simp only [UnitStep] <;> omega

theorem gam_inj (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnU : (nU : ℤ) = Yl - 2 * M + 1)
    (hnD : (nD : ℤ) = Yk - 2 * M + 1) (hnB : (nB : ℤ) = σ * (Xk - Xl) - 1) :
    (gam c p1 k σ Xl Xk Yk M nU nD nB).Inj := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h.arith
  have hp := h.hp1k
  have hk := h.hk
  have hd := h.hdir
  have hXX : Xl ≠ Xk := by rcases h.hσ with rfl | rfl <;> omega
  refine cat4_inj (vert_inj _ _ _ (Or.inl rfl) _) ?_ (vert_inj _ _ _ (Or.inr rfl) _)
    (horiz_inj _ _ _ (by rcases h.hσ with rfl | rfl <;> simp) _) ?_ ?_ ?_ ?_ ?_ ?_
  · refine arc_inj _ _ _ (fun j hj1 hj2 => h.hadj _ (by omega)) ?_
    intro i i' _ h2 _ h4 e
    exact h.hinj i i' (by omega) (by omega) e
  · rintro ⟨x, y⟩ hA hB
    have a := memA hnU hA
    rcases memB h hB with ⟨i, h1, h2, e1, e2⟩ | ⟨i, h1, h2, e1, e2⟩
    · omega
    · by_cases hi : i = p1
      · subst hi
        have := h.hYl
        omega
      · have := h.hvl i (by omega) hi (by omega)
        omega
  · rintro ⟨x, y⟩ hA hC
    have := memA hnU hA
    have := memC hnD hC
    omega
  · rintro ⟨x, y⟩ hA hD
    have := memA hnU hA
    have := memD h hnB hD
    omega
  · rintro ⟨x, y⟩ hB hC
    have a := memC hnD hC
    rcases memB h hB with ⟨i, h1, h2, e1, e2⟩ | ⟨i, h1, h2, e1, e2⟩
    · omega
    · by_cases hi : i = k
      · subst hi
        have := h.hYk
        omega
      · have := h.hvk i (by omega) hi (by omega)
        omega
  · rintro ⟨x, y⟩ hB hD
    have a := memD h hnB hD
    rcases memB h hB with ⟨i, h1, h2, e1, e2⟩ | ⟨i, h1, h2, e1, e2⟩
    · have := h.hM i (by omega)
      omega
    · have := h.glue_low (i := i) (by omega)
      omega
  · rintro ⟨x, y⟩ hC hD
    have := memC hnD hC
    have := memD h hnB hD
    omega

/-! ### Points off Γ -/

theorem off_dbl (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnU : (nU : ℤ) = Yl - 2 * M + 1)
    (hnD : (nD : ℤ) = Yk - 2 * M + 1) (hnB : (nB : ℤ) = σ * (Xk - Xl) - 1) {i : ℕ}
    (hi1 : k + 1 ≤ i) (hi2 : i < len) : ¬ (gam c p1 k σ Xl Xk Yk M nU nD nB).Mem (dbl (c i)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h.arith
  have hk := h.hk
  intro hq
  rcases cat4_mem.1 hq with hq | hq | hq | hq
  · have := memA hnU hq
    omega
  · rcases memB h hq with ⟨i', h1, h2, e1, e2⟩ | ⟨i', h1, h2, e1, e2⟩
    · have := h.hinj i i' hi2 (by omega) (pos_ext (by omega) (by omega))
      omega
    · have hn := h.hadj i' (by omega)
      rw [nbr_iff] at hn
      omega
  · have := memC hnD hq
    omega
  · have := memD h hnB hq
    omega

theorem off_mid (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnU : (nU : ℤ) = Yl - 2 * M + 1)
    (hnD : (nD : ℤ) = Yk - 2 * M + 1) (hnB : (nB : ℤ) = σ * (Xk - Xl) - 1) {i : ℕ}
    (hi1 : k + 1 ≤ i) (hi2 : i + 1 < len) :
    ¬ (gam c p1 k σ Xl Xk Yk M nU nD nB).Mem (midP (c i) (c (i + 1))) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h.arith
  have hk := h.hk
  have hp := h.hp1k
  have hgl := h.glue_low hi2
  intro hq
  rcases cat4_mem.1 hq with hq | hq | hq | hq
  · have := memA hnU hq
    have := h.hvl i hi2 (by omega) (by omega)
    omega
  · rcases memB h hq with ⟨i', h1, h2, e1, e2⟩ | ⟨i', h1, h2, e1, e2⟩
    · have hn := h.hadj i hi2
      rw [nbr_iff] at hn
      omega
    · have e : midP (c i) (c (i + 1)) = midP (c i') (c (i' + 1)) := by
        simp only [midP, Prod.mk.injEq]
        exact ⟨e1, e2⟩
      rcases midP_inj (h.hadj i hi2) (h.hadj i' (by omega)) e with ⟨e3, -⟩ | ⟨-, e4⟩
      · have := h.hinj i i' (by omega) (by omega) e3
        omega
      · have := h.hinj (i + 1) i' hi2 (by omega) e4
        omega
  · have := memC hnD hq
    have := h.hvk i hi2 (by omega) (by omega)
    omega
  · have := memD h hnB hq
    omega

theorem off_col (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnU : (nU : ℤ) = Yl - 2 * M + 1)
    (hnD : (nD : ℤ) = Yk - 2 * M + 1) (hnB : (nB : ℤ) = σ * (Xk - Xl) - 1) {X Yg : ℤ}
    (hXo : X % 2 = 1) (hX1 : min Xl Xk < X) (hX2 : X < max Xl Xk)
    (harc : ∀ i, p1 ≤ i → i ≤ k → c i 0 + c (i + 1) 0 = X → Yg ≤ c i 1 + c (i + 1) 1)
    {y : ℤ} (hy1 : 2 * M - 1 < y) (hy2 : y < Yg) :
    ¬ (gam c p1 k σ Xl Xk Yk M nU nD nB).Mem (X, y) := by
  intro hq
  rcases cat4_mem.1 hq with hq | hq | hq | hq
  · have := memA hnU hq
    omega
  · rcases memB h hq with ⟨i', h1, h2, e1, e2⟩ | ⟨i', h1, h2, e1, e2⟩
    · omega
    · have := harc i' h1 h2 e1.symm
      omega
  · have := memC hnD hq
    omega
  · have := memD h hnB hq
    omega

/-! ### Indexing Γ -/

theorem gam_f_B (t : ℕ) (ht : t < 2 * (k - p1) + 1) :
    (gam c p1 k σ Xl Xk Yk M nU nD nB).f (nU + t) = dpt c (2 * p1 + 1 + t) :=
  cat4_f_B ht

theorem gam_f_C (t : ℕ) (ht : t < nD) :
    (gam c p1 k σ Xl Xk Yk M nU nD nB).f (nU + (2 * (k - p1) + 1) + t) =
      (Xk, Yk - 1 + -1 * (t : ℤ)) :=
  cat4_f_C ht

theorem gam_f_D (t : ℕ) :
    (gam c p1 k σ Xl Xk Yk M nU nD nB).f (nU + (2 * (k - p1) + 1) + nD + t) =
      (Xk - σ + -σ * (t : ℤ), 2 * M - 1) :=
  cat4_f_D t

/-! ### The core -/



/-- **Claim U core.** A glue `j ≥ k + 1` of the tail on a line `X` strictly between `Xl` and
`Xk` is not below the glues of `c[p1..k]` on `X`. -/
theorem coreU (h : UHyp c len p1 k σ Xl Yl Xk Yk M) {X Yg : ℤ} (hXo : X % 2 = 1)
    (hX1 : min Xl Xk < X) (hX2 : X < max Xl Xk)
    (harc : ∀ i, p1 ≤ i → i ≤ k → c i 0 + c (i + 1) 0 = X → Yg ≤ c i 1 + c (i + 1) 1)
    {j : ℕ} (hj : k + 1 ≤ j) (hjl : j + 1 < len) (hjX : c j 0 + c (j + 1) 0 = X) :
    Yg ≤ c j 1 + c (j + 1) 1 := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h.arith
  have hk := h.hk
  have hp := h.hp1k
  have hd := h.hdir
  have hgl := h.glue_low hjl
  obtain ⟨nU, hnU⟩ : ∃ n : ℕ, (n : ℤ) = Yl - 2 * M + 1 :=
    ⟨_, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨nD, hnD⟩ : ∃ n : ℕ, (n : ℤ) = Yk - 2 * M + 1 :=
    ⟨_, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨nB, hnB⟩ : ∃ n : ℕ, (n : ℤ) = σ * (Xk - Xl) - 1 :=
    ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have hb1 : 2 ≤ σ * (Xk - X) := by rcases h.hσ with rfl | rfl <;> omega
  have hb2 : σ * (Xk - X) < σ * (Xk - Xl) := by rcases h.hσ with rfl | rfl <;> omega
  obtain ⟨t0, ht0⟩ : ∃ t : ℕ, (t : ℤ) = σ * (Xk - X) - 2 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have ex0 : Xk - σ + -σ * (t0 : ℤ) = X + σ := by rcases h.hσ with rfl | rfl <;> omega
  have ex1 : Xk - σ + -σ * ((t0 + 1 : ℕ) : ℤ) = X := by
    rcases h.hσ with rfl | rfl <;> push_cast <;> omega
  -- the closed walk
  obtain ⟨w, hw⟩ : ∃ w : ClosedWalk,
      w = (gam c p1 k σ Xl Xk Yk M nU nD nB).close (gam_steps h hnU hnD)
        (gam_close h hnU hnB) := ⟨_, rfl⟩
  have hwl : w.length = nU + (2 * (k - p1) + 1) + nD + nB := by subst hw; rfl
  have hwv : ∀ i, i < nU + (2 * (k - p1) + 1) + nD + nB →
      w.vertex i = (gam c p1 k σ Xl Xk Yk M nU nD nB).f i := by
    intro i hi; subst hw; exact close_vertex hi
  have hwvis : ∀ q, w.Visits q ↔ (gam c p1 k σ Xl Xk Yk M nU nD nB).Mem q := by
    intro q; subst hw; exact close_visits (by rw [gam_n]; omega)
  have hws : w.IsSimple := by
    subst hw; exact close_isSimple (by rw [gam_n]; omega) (gam_inj h hnU hnD hnB)
  -- chain: the bottom point of the column `X` and the first tail cell are on the same side
  obtain ⟨nY, hnY⟩ : ∃ n : ℕ, (n : ℤ) = c j 1 + c (j + 1) 1 - (2 * M - 1 + 1) :=
    ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have hcol := vp_vert w X (2 * M - 1 + 1) 1 (Or.inl rfl) nY (fun i hi => by
    rw [hwvis]
    exact off_col h hnU hnD hnB hXo hX1 hX2 harc (by omega) (by omega))
  have e1 : ((X, 2 * M - 1 + 1 + 1 * (nY : ℤ)) : Point) = midP (c j) (c (j + 1)) := by
    simp only [midP, Prod.mk.injEq]; omega
  rw [e1] at hcol
  have hstep := w.vertexParity_eq_of_unitStep (unitStep_dbl_midP (h.hadj j hjl)).1
    (by rw [hwvis]; exact off_dbl h hnU hnD hnB hj (by omega))
    (by rw [hwvis]; exact off_mid h hnU hnD hnB hj hjl)
  have halong := side_eq_along w (fun t => c (k + 1 + t)) (j - (k + 1))
    (fun t ht => by
      show Nbr (c (k + 1 + t)) (c (k + 1 + (t + 1)))
      rw [← Nat.add_assoc]; exact h.hadj _ (by omega))
    (fun t ht => by
      show ¬ w.Visits (dbl (c (k + 1 + t)))
      rw [hwvis]; exact off_dbl h hnU hnD hnB (by omega) (by omega))
    (fun t ht => by
      show ¬ w.Visits (midP (c (k + 1 + t)) (c (k + 1 + (t + 1))))
      rw [hwvis, ← Nat.add_assoc]; exact off_mid h hnU hnD hnB (by omega) (by omega))
  simp only [show k + 1 + (j - (k + 1)) = j by omega, Nat.add_zero] at halong
  have hm : dbl (c (k + 1)) = (Xk + σ, Yk) := by
    have := h.hgk
    simp only [dbl, Prod.mk.injEq]; omega
  rw [hm] at halong
  have chain : w.vertexParity (X, 2 * M - 1 + 1) = w.vertexParity (Xk + σ, Yk) := by
    rw [← hcol, ← hstep, halong]
  have hmoff : ¬ w.Visits (Xk + σ, Yk) := by
    rw [hwvis, ← hm]; exact off_dbl h hnU hnD hnB le_rfl hk
  have hXoff : ¬ w.Visits (X, 2 * M - 1 + 1) := by
    rw [hwvis]; exact off_col h hnU hnD hnB hXo hX1 hX2 harc (by omega) (by omega)
  -- the corner at `mid g_k`
  have hv0 : w.vertex (nU + (2 * (k - p1) - 1)) = (Xk - σ, Yk) := by
    rw [hwv _ (by omega), gam_f_B _ (by omega),
      dpt_of_even (show 2 * p1 + 1 + (2 * (k - p1) - 1) = 2 * k by omega)]
    simp only [dbl, Prod.mk.injEq]; omega
  have hv1 : w.vertex (nU + (2 * (k - p1) - 1) + 1) = (Xk, Yk) := by
    rw [hwv _ (by omega), show nU + (2 * (k - p1) - 1) + 1 = nU + 2 * (k - p1) by omega,
      gam_f_B _ (by omega), dpt_of_odd (show 2 * p1 + 1 + 2 * (k - p1) = 2 * k + 1 by omega)]
    have := h.hXk
    have := h.hYk
    simp only [midP, Prod.mk.injEq]; omega
  have hv2 : w.vertex (nU + (2 * (k - p1) - 1) + 1 + 1) = (Xk, Yk - 1) := by
    rw [hwv _ (by omega),
      show nU + (2 * (k - p1) - 1) + 1 + 1 = nU + (2 * (k - p1) + 1) + 0 by omega,
      gam_f_C _ (by omega)]
    simp
  have hmstep : UnitStep (w.vertex (nU + (2 * (k - p1) - 1) + 1)) (Xk + σ, Yk) := by
    rw [hv1]; exact unitStep_horiz _ _ _ h.hσ
  have T := side_of_turn w hws (i := nU + (2 * (k - p1) - 1)) (by rw [hwl]; omega) hmstep
    (by rw [hv0]; intro e; simp only [Prod.mk.injEq] at e; rcases h.hσ with rfl | rfl <;> omega)
    (by rw [hv2]; intro e; simp only [Prod.mk.injEq] at e; omega)
  have VPm := vertexParity_eq_leftCell w hmstep hmoff
  -- the bottom step below `X`
  have hvb : w.vertex (nU + (2 * (k - p1) + 1) + nD + t0) = (X + σ, 2 * M - 1) := by
    rw [hwv _ (by omega), gam_f_D, ex0]
  have hvb1 : w.vertex (nU + (2 * (k - p1) + 1) + nD + t0 + 1) = (X, 2 * M - 1) := by
    rw [hwv _ (by omega), show nU + (2 * (k - p1) + 1) + nD + t0 + 1 =
      nU + (2 * (k - p1) + 1) + nD + (t0 + 1) by omega, gam_f_D, ex1]
  have hray : ∀ j' ≤ w.length, (w.vertex j').1 = (w.vertex (nU + (2 * (k - p1) + 1) + nD + t0 + 1)).1 →
      (w.vertex (nU + (2 * (k - p1) + 1) + nD + t0 + 1)).2 ≤ (w.vertex j').2 := by
    intro j' hj' _
    rw [hvb1]
    exact gam_low h hnU hnD hnB _ ((hwvis _).1 ⟨j', hj', rfl⟩)
  have R := rightParity_eq w hws (i := nU + (2 * (k - p1) - 1) + 1)
    (j := nU + (2 * (k - p1) + 1) + nD + t0) (by rw [hwl]; omega) (by rw [hwl]; omega)
  rw [hv2, hv1, hv0] at T
  rw [hv2, hv1] at R
  rw [hv1] at VPm
  rcases h.hσ with rfl | rfl
  · -- σ = 1: the bottom step runs west, inside is on the right
    have sr := sr_west w hws (i := nU + (2 * (k - p1) + 1) + nD + t0) (by rw [hwl]; omega)
      (by rw [hvb, hvb1]; simp) hray
    rw [hvb, hvb1] at sr R
    have hc : rightCell (X + 1, 2 * M - 1) (X, 2 * M - 1) = (X, 2 * M - 1) := by
      have := rightCell_west (a := X + 1) (b := 2 * M - 1)
      simpa using this
    rw [hc] at sr R
    have corner := parity_eq_vertexParity_of_corner w hXoff (c := (X, 2 * M - 1)) (Or.inr rfl)
      (Or.inl (by show (2 * M - 1 : ℤ) = 2 * M - 1 + 1 - 1; ring))
    have hL : w.parity (leftCell (Xk, Yk) (Xk + 1, Yk)) = 1 := by
      rw [← VPm, ← chain, ← corner, sr.2]
    have hR : w.parity (rightCell (Xk, Yk) (Xk, Yk - 1)) = 1 := by rw [R, sr.2]
    have ht := T.1 (by rw [hL, hR])
    have e2 : ((Xk - 1, Yk) : Point) - (Xk, Yk) = (-1, 0) := by ext <;> simp
    have e3 : ((Xk, Yk - 1) : Point) - (Xk, Yk) = (0, -1) := by ext <;> simp
    have e4 : ((Xk + 1, Yk) : Point) - (Xk, Yk) = (1, 0) := by ext <;> simp
    rw [e2, e3, e4] at ht
    revert ht
    simp [tauP, rhoP]
  · -- σ = -1: the bottom step runs east, inside is on the left
    have sr := sr_east w hws (i := nU + (2 * (k - p1) + 1) + nD + t0) (by rw [hwl]; omega)
      (by rw [hvb, hvb1]; simp) hray
    rw [hvb, hvb1] at sr R
    have hc : leftCell (X + -1, 2 * M - 1) (X, 2 * M - 1) = (X + -1, 2 * M - 1) := by
      have := leftCell_east (a := X + -1) (b := 2 * M - 1)
      simpa using this
    rw [hc] at sr
    have corner := parity_eq_vertexParity_of_corner w hXoff (c := (X + -1, 2 * M - 1))
      (Or.inl (by show X + -1 = X - 1; ring))
      (Or.inl (by show (2 * M - 1 : ℤ) = 2 * M - 1 + 1 - 1; ring))
    have hL : w.parity (leftCell (Xk, Yk) (Xk + -1, Yk)) = 1 := by
      rw [← VPm, ← chain, ← corner, sr.2]
    have e2 : ((Xk - -1, Yk) : Point) - (Xk, Yk) = (1, 0) := by ext <;> simp
    have e3 : ((Xk, Yk - 1) : Point) - (Xk, Yk) = (0, -1) := by ext <;> simp
    have e4 : ((Xk + -1, Yk) : Point) - (Xk, Yk) = (-1, 0) := by ext <;> simp
    rw [e2, e3, e4] at T
    have heq := T.2 (by simp [tauP, rhoP])
    rw [hL, R, sr.1] at heq
    exact absurd heq (by decide)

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

/-- **Claim U** (ANSWER-d7 §3) for one line `X`, list form. -/
theorem claimU {S : System 2 Label} {P D : List (PTile Label)} {k p1 g : ℕ} {x2 X : ℤ}
    (hE : IsPath S (P.take (k + 1) ++ D.dropLast)) (hD2 : 2 ≤ D.length)
    (hk : k + 1 < P.length) (hD0 : (tl D 0).1 = ps P (k + 1)) (hp1k : p1 < k)
    (hx2 : x2 % 2 = 1) (hl : VisibleGlueOn (P.take (k + 1) ++ D.dropLast) x2 p1)
    (hvisk : Visible (P.take (k + 1) ++ D.dropLast) k)
    (hdirk : ps P (k + 1) 0 - ps P k 0 = ps P (p1 + 1) 0 - ps P p1 0)
    (hbeyond : 0 < (ps P (p1 + 1) 0 - ps P p1 0) * (mid2 P k 0 - x2))
    (hXo : X % 2 = 1) (hX1 : min x2 (mid2 P k 0) < X) (hX2 : X < max x2 (mid2 P k 0))
    (hg : VisibleGlueOn P X g) (hgk : g < k) :
    VisibleGlueOn (P.take (k + 1) ++ D.dropLast) X g := by
  obtain ⟨E, hEdef⟩ : ∃ E, E = P.take (k + 1) ++ D.dropLast := ⟨_, rfl⟩
  rw [← hEdef] at hE hl hvisk ⊢
  have hlen : E.length = k + 1 + (D.length - 1) := by
    subst hEdef; simp only [List.length_append, List.length_take, List.length_dropLast]; omega
  have hpsl : ∀ i, i ≤ k → ps E i = ps P i := fun i hi => by
    subst hEdef; unfold ps; rw [tl_take_append_le P _ (by omega) hi]
  have hpsk : ps E (k + 1) = ps P (k + 1) := by
    subst hEdef; unfold ps
    rw [tl_take_append_gt P _ (by omega) (by omega), Nat.sub_self, tl_dropLast_zero hD2, hD0]
    rfl
  have hXk : mid2 P k 0 = ps E k 0 + ps E (k + 1) 0 := by
    show ps P k 0 + ps P (k + 1) 0 = _
    rw [hpsl k le_rfl, hpsk]
  rw [hXk] at hX1 hX2 hbeyond
  rw [← hpsl (p1 + 1) (by omega), ← hpsl p1 (by omega)] at hbeyond hdirk
  rw [← hpsl k le_rfl, ← hpsk] at hdirk
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ps E (p1 + 1) 0 - ps E p1 0 := ⟨_, rfl⟩
  rw [← hσ] at hbeyond hdirk
  obtain ⟨M, hM⟩ := exists_lower_bound (fun i => ps E i 1) E.length
  have n1 := nbr_of_isPath hE (i := p1) (by omega)
  rw [nbr_iff] at n1
  have hXl : ps E p1 0 + ps E (p1 + 1) 0 = x2 := hl.2.1
  have hU : UHyp (ps E) E.length p1 k σ x2 (ps E p1 1 + ps E (p1 + 1) 1)
      (ps E k 0 + ps E (k + 1) 0) (ps E k 1 + ps E (k + 1) 1) M :=
    { hσ := by omega
      hadj := fun i hi => nbr_of_isPath hE hi
      hinj := hE.2
      hp1k := hp1k
      hk := by omega
      hg1 := ⟨by omega, by omega⟩
      hgk := ⟨by omega, hvisk.2.1⟩
      hXl := hXl
      hYl := rfl
      hXk := rfl
      hYk := rfl
      hdir := hbeyond
      hvl := fun i hi hne hx => not_lt.1 (hl.2.2 i hi hne hx)
      hvk := fun i hi hne hx => by
        have := hvisk.2.2 i hi hne
        change ¬ (ps E i 0 + ps E (i + 1) 0 = ps E k 0 + ps E (k + 1) 0 ∧
          ps E i 1 + ps E (i + 1) 1 ≤ ps E k 1 + ps E (k + 1) 1) at this
        omega
      hM := hM }
  have harc : ∀ i, p1 ≤ i → i ≤ k → ps E i 0 + ps E (i + 1) 0 = X →
      mid2 P g 1 ≤ ps E i 1 + ps E (i + 1) 1 := by
    intro i hi1 hi2 hix
    by_cases hik : i = k
    · subst hik; omega
    · rw [hpsl i (by omega), hpsl (i + 1) (by omega)] at hix ⊢
      by_cases hig : i = g
      · subst hig; exact le_rfl
      · exact not_lt.1 (hg.2.2 i (show i + 1 < P.length by omega) hig hix)
  refine ⟨show g + 1 < E.length by omega, ?_, ?_⟩
  · show ps E g 0 + ps E (g + 1) 0 = X
    rw [hpsl g (by omega), hpsl (g + 1) (by omega)]
    exact hg.2.1
  · intro j hj hne hjx
    change ps E j 0 + ps E (j + 1) 0 = X at hjx
    change ¬ (ps E j 1 + ps E (j + 1) 1 < ps E g 1 + ps E (g + 1) 1)
    rw [hpsl g (by omega), hpsl (g + 1) (by omega)]
    rcases Nat.lt_or_ge j k with hjk | hjk
    · rw [hpsl j (by omega), hpsl (j + 1) (by omega)] at hjx ⊢
      exact hg.2.2 j (show j + 1 < P.length by omega) hne hjx
    · rcases Nat.eq_or_lt_of_le hjk with rfl | hjk
      · omega
      · have := coreU hU hXo hX1 hX2 harc (j := j) (by omega) hj hjx
        exact not_lt.2 this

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

theorem cross_up {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) (c : ℤ)
    (a : ℕ) (ha : ps P a 0 ≤ c) (b : ℕ) (hab : a ≤ b) (hb : b < P.length)
    (hc : c < ps P b 0) : ∃ j, a ≤ j ∧ j < b ∧ mid2 P j 0 = 2 * c + 1 := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b hab ih =>
    by_cases h : ps P b 0 ≤ c
    · refine ⟨b, hab, by omega, ?_⟩
      have := (nbr_iff _ _).1 (nbr_of_isPath hP (i := b) hb)
      show ps P b 0 + ps P (b + 1) 0 = 2 * c + 1
      omega
    · obtain ⟨j, h1, h2, h3⟩ := ih (by omega) (by omega)
      exact ⟨j, h1, by omega, h3⟩

theorem cross_down {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) (c : ℤ)
    (a : ℕ) (ha : c + 1 ≤ ps P a 0) (b : ℕ) (hab : a ≤ b) (hb : b < P.length)
    (hc : ps P b 0 ≤ c) : ∃ j, a ≤ j ∧ j < b ∧ mid2 P j 0 = 2 * c + 1 := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b hab ih =>
    by_cases h : c + 1 ≤ ps P b 0
    · refine ⟨b, hab, by omega, ?_⟩
      have := (nbr_iff _ _).1 (nbr_of_isPath hP (i := b) hb)
      show ps P b 0 + ps P (b + 1) 0 = 2 * c + 1
      omega
    · obtain ⟨j, h1, h2, h3⟩ := ih (by omega) (by omega)
      exact ⟨j, h1, by omega, h3⟩

theorem adj_of_isPath {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) :
    RepKey.Adj (fun i => ps P i 0) (fun i => ps P i 1) (P.length - 1) := by
  intro j hj
  have := (nbr_iff _ _).1 (nbr_of_isPath hP (i := j) (by omega))
  dsimp only
  omega

theorem inj_of_isPath {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P)
    (hn : 0 < P.length) : ∀ i j, i ≤ P.length - 1 → j ≤ P.length - 1 →
      ps P i 0 = ps P j 0 → ps P i 1 = ps P j 1 → i = j :=
  fun i j hi hj h0 h1 => hP.2 i j (by omega) (by omega) (pos_ext h0 h1)

theorem vis_of_glueOn {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P)
    {x2 : ℤ} {j : ℕ} (hx : x2 % 2 = 1) (h : VisibleGlueOn P x2 j) :
    RepKey.Vis (fun i => ps P i 0) (fun i => ps P i 1) (P.length - 1) j := by
  have hj : j + 1 < P.length := h.1
  obtain ⟨c, hc⟩ : ∃ c, x2 = 2 * c + 1 := ⟨(x2 - 1) / 2, by omega⟩
  subst hc
  refine RepKey.lowest_vis _ _ _ (adj_of_isPath hP) (inj_of_isPath hP (by omega)) c j
    ⟨⟨by omega, h.2.1⟩, ?_⟩
  rintro k ⟨hk, hkx⟩
  by_cases hkj : k = j
  · subst hkj; exact le_rfl
  · exact not_lt.1 (h.2.2 k (show k + 1 < P.length by omega) hkj hkx)

omit [DecidableEq Label] in
theorem vis_of_visible {P : List (PTile Label)} {k : ℕ} (h : Visible P k) :
    RepKey.Vis (fun i => ps P i 0) (fun i => ps P i 1) (P.length - 1) k := by
  have hk : k + 1 < P.length := h.1
  exact ⟨by omega, h.2.1, fun j hj hne => h.2.2 j (show j + 1 < P.length by omega) hne⟩

theorem sgn_mul {σ a : ℤ} (h : σ = 1 ∨ σ = -1) :
    0 < σ * a ↔ (σ = 1 ∧ 0 < a) ∨ (σ = -1 ∧ a < 0) := by
  rcases h with rfl | rfl <;> constructor <;> intro h' <;> omega

/-- KEY^ε, order part: glue `k` comes after `g_l` and points the same way. -/
theorem key_order {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P)
    (htop : ∀ i, i + 1 < P.length → ps P i 1 < ps P (P.length - 1) 1)
    {p1 k : ℕ} {x2 : ℤ} (hx2 : x2 % 2 = 1) (hl : VisibleGlueOn P x2 p1) (hk : Visible P k)
    (hbeyond : 0 < (ps P (p1 + 1) 0 - ps P p1 0) * (mid2 P k 0 - x2)) :
    p1 < k ∧ ps P (k + 1) 0 - ps P k 0 = ps P (p1 + 1) 0 - ps P p1 0 := by
  have hn : p1 + 1 < P.length := hl.1
  have hl0 : ps P p1 0 + ps P (p1 + 1) 0 = x2 := hl.2.1
  have htop' : ∀ i, i < P.length - 1 → ps P i 1 < ps P (P.length - 1) 1 :=
    fun i hi => htop i (by omega)
  have := RepKey.after_visible (fun i => ps P i 0) (fun i => ps P i 1) _ (adj_of_isPath hP)
    (inj_of_isPath hP (by omega)) htop' p1 k (vis_of_glueOn hP hx2 hl) (vis_of_visible hk)
    (by
      show 0 < (ps P (p1 + 1) 0 - ps P p1 0) *
        ((ps P k 0 + ps P (k + 1) 0) - (ps P p1 0 + ps P (p1 + 1) 0))
      rw [hl0]; exact hbeyond)
  exact this

/-- KEY^ε, between part: on an odd line strictly between `l` and the line of glue `k`, `P` has
a lowest glue, and its index lies in `(p1, k)`. -/
theorem key_between {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P)
    (htop : ∀ i, i + 1 < P.length → ps P i 1 < ps P (P.length - 1) 1)
    {p1 k : ℕ} {x2 X : ℤ} (hx2 : x2 % 2 = 1) (hl : VisibleGlueOn P x2 p1) (hk : Visible P k)
    (hbeyond : 0 < (ps P (p1 + 1) 0 - ps P p1 0) * (mid2 P k 0 - x2))
    (hXo : X % 2 = 1) (hX1 : min x2 (mid2 P k 0) < X) (hX2 : X < max x2 (mid2 P k 0)) :
    ∃ g, VisibleGlueOn P X g ∧ p1 < g ∧ g < k := by
  have hn : p1 + 1 < P.length := hl.1
  have hkn : k + 1 < P.length := hk.1
  have hl0 : ps P p1 0 + ps P (p1 + 1) 0 = x2 := hl.2.1
  have htop' : ∀ i, i < P.length - 1 → ps P i 1 < ps P (P.length - 1) 1 :=
    fun i hi => htop i (by omega)
  obtain ⟨hpk, hdk⟩ := key_order hP htop hx2 hl hk hbeyond
  have hk0 : mid2 P k 0 = ps P k 0 + ps P (k + 1) 0 := rfl
  rw [hk0] at hbeyond hX1 hX2
  have hd1 := RepKey.dir_pm (fun i => ps P i 0) (fun i => ps P i 1) _ (adj_of_isPath hP) p1
    (vis_of_glueOn hP hx2 hl)
  dsimp only at hd1
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = ps P (p1 + 1) 0 - ps P p1 0 := ⟨_, rfl⟩
  rw [← hσdef] at hd1 hdk hbeyond
  have hb' := (sgn_mul hd1).1 hbeyond
  obtain ⟨j0, -, hj0k, hj0x⟩ : ∃ j, p1 + 1 ≤ j ∧ j < k ∧ mid2 P j 0 = X := by
    obtain ⟨c, hc⟩ : ∃ c, X = 2 * c + 1 := ⟨(X - 1) / 2, by omega⟩
    rw [hc]
    rcases hd1 with hd | hd
    · exact cross_up hP c (p1 + 1) (by omega) k (by omega) (by omega) (by omega)
    · exact cross_down hP c (p1 + 1) (by omega) k (by omega) (by omega) (by omega)
  obtain ⟨g, hg⟩ := exists_visibleGlueOn (P := P) (j0 := j0) (by omega) hj0x
  have hg0 : ps P g 0 + ps P (g + 1) 0 = X := hg.2.1
  have hvg := vis_of_glueOn hP hXo hg
  obtain ⟨hpg, hdg⟩ := RepKey.after_visible (fun i => ps P i 0) (fun i => ps P i 1) _
    (adj_of_isPath hP) (inj_of_isPath hP (by omega)) htop' p1 g (vis_of_glueOn hP hx2 hl) hvg
    (by
      show 0 < (ps P (p1 + 1) 0 - ps P p1 0) *
        ((ps P g 0 + ps P (g + 1) 0) - (ps P p1 0 + ps P (p1 + 1) 0))
      rw [← hσdef, hl0, hg0]
      exact (sgn_mul hd1).2 (by omega))
  rw [← hσdef] at hdg
  obtain ⟨hgk, -⟩ := RepKey.after_visible (fun i => ps P i 0) (fun i => ps P i 1) _
    (adj_of_isPath hP) (inj_of_isPath hP (by omega)) htop' g k hvg (vis_of_visible hk)
    (by
      show 0 < (ps P (g + 1) 0 - ps P g 0) *
        ((ps P k 0 + ps P (k + 1) 0) - (ps P g 0 + ps P (g + 1) 0))
      rw [hdg, hg0]
      exact (sgn_mul hd1).2 (by omega))
  exact ⟨g, hg, hpg, hgk⟩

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

omit [DecidableEq Label] in
theorem outputDir_of_coords {P : List (PTile Label)} {i : ℕ} {s : Side} (hi : i + 1 < P.length)
    (h0 : ps P (i + 1) 0 = ps P i 0 + Profile.sign s) (h1 : ps P (i + 1) 1 = ps P i 1) :
    OutputDir P i s.dir := by
  refine ⟨hi, pos_ext ?_ ?_⟩ <;>
  cases s <;>
    simp only [Side.dir, Profile.sign, Position.translate_apply, east_step_zero, east_step_one,
      west_step_zero, west_step_one] at h0 h1 ⊢ <;> omega

theorem eps_eq_of {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) {x2 : ℤ}
    {v : ℕ} {s : Side} (hv : VisibleGlueOn P x2 v) (hd : OutputDir P v s.dir) :
    Profile.eps x2 P = s := by
  unfold Profile.eps
  cases s with
  | minus => rw [if_pos ⟨v, hv, hd⟩]
  | plus =>
    rw [if_neg]
    rintro ⟨i, hi, hw⟩
    have := lowest_unique hP hv hi
    subst this
    have a := (outputDir_coords (s := .plus) hd).1
    have b := (outputDir_coords (s := .minus) hw).1
    simp only [Profile.sign] at a b
    omega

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

theorem rec_tl_le {i : ℕ} (hi : i ≤ R.k) : tl (P.take (R.k + 1) ++ R.D.dropLast) i = tl P i :=
  tl_take_append_le P _ (by have := rec_kP R; omega) hi

theorem rec_ps_le {i : ℕ} (hi : i ≤ R.k) : ps (P.take (R.k + 1) ++ R.D.dropLast) i = ps P i :=
  ps_take_append_le P _ (by have := rec_kP R; omega) hi

theorem rec_ps_succ (hD2 : 2 ≤ R.D.length) :
    ps (P.take (R.k + 1) ++ R.D.dropLast) (R.k + 1) = ps P (R.k + 1) :=
  ps_rec_succ (by have := rec_kP R; omega) hD2 (rec_D0 R)

theorem rec_eps : Profile.eps (ell2 S m) P = R.s := by
  obtain ⟨v, hv, hd⟩ := R.vis
  exact eps_eq_of (rec_hsucc R).1.1 hv hd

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

theorem lam_odd {x2 : ℤ} (hx2 : x2 % 2 = 1) (e : Side) (s : ℕ) :
    Profile.lam2 x2 e s % 2 = 1 := by
  cases e <;> simp only [Profile.lam2, Profile.sign] <;> omega

/-- Where the lines `λ^ε_s`, `1 ≤ s ≤ t`, lie. -/
theorem lam_range {x2 X : ℤ} {e : Side} (hx2 : x2 % 2 = 1) (hX : X % 2 = 1)
    (hb : 0 < Profile.sign e * (X - x2)) {s : ℕ} (hs1 : 1 ≤ s)
    (hst : s ≤ Profile.depthAt x2 e X) :
    0 ≤ Profile.sign e * (Profile.lam2 x2 e s - x2) ∧
      0 ≤ Profile.sign e * (X - Profile.lam2 x2 e s) ∧
      (Profile.lam2 x2 e s = x2 ↔ s = 1) ∧
      (Profile.lam2 x2 e s = X ↔ s = Profile.depthAt x2 e X) := by
  cases e <;> simp only [Profile.lam2, Profile.sign, Profile.depthAt] at hb hst ⊢ <;>
    exact ⟨by omega, by omega, ⟨fun h => by omega, fun h => by omega⟩,
      ⟨fun h => by omega, fun h => by omega⟩⟩

theorem rec_clear_line {s : ℕ} (hs1 : 1 ≤ s)
    (hst : s ≤ Profile.depthAt (ell2 S m) R.s (mid2 P R.k 0)) :
    SeedClearOf S (Profile.lam2 (ell2 S m) R.s s) := by
  have h := lam_range (ell2_odd S m) (rec_k_odd R) (rec_beyond R) hs1 hst
  obtain ⟨s', k, D, vis, encl, low, same, turn, cut, full, clear⟩ := R
  apply clear
  cases s' <;> simp only [Profile.sign] at h ⊢ <;> omega

/-- **Lowest glues on the lines `λ^ε_s`** (Claim U with KEY^ε). -/
theorem rec_line (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m) (hD2 : 2 ≤ R.D.length)
    {s : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ Profile.depthAt (ell2 S m) R.s (mid2 P R.k 0)) :
    ∃ p, p ≤ R.k ∧ VisibleGlueOn P (Profile.lam2 (ell2 S m) R.s s) p ∧
      VisibleGlueOn (P.take (R.k + 1) ++ R.D.dropLast) (Profile.lam2 (ell2 S m) R.s s) p ∧
      OutputDir P p R.s.dir ∧
      (∀ p1, VisibleGlueOn P (ell2 S m) p1 → 2 ≤ s → p1 < p) ∧
      Profile.y (ell2 S m) P s = ((mid2 P p 1 : ℤ) : WithTop ℤ) := by
  have hP : IsPath S P := (rec_hsucc R).1.1
  have htop := hsucc_top hbelow (rec_hsucc R)
  have hk := rec_kP R
  have hx2 := ell2_odd S m
  obtain ⟨p1, hl, hd1, hlE⟩ := rec_p1 R
  have hc1 := outputDir_coords hd1
  have hb := rec_beyond R
  have hbeyond : 0 < (ps P (p1 + 1) 0 - ps P p1 0) * (mid2 P R.k 0 - ell2 S m) := by
    rw [hc1.1, add_sub_cancel_left]; exact hb
  obtain ⟨hp1k, hdirk⟩ := key_order hP htop hx2 hl (rec_visP R) hbeyond
  have hrange := lam_range hx2 (rec_k_odd R) hb hs1 hst
  have hy : ∀ p, VisibleGlueOn P (Profile.lam2 (ell2 S m) R.s s) p →
      Profile.y (ell2 S m) P s = ((mid2 P p 1 : ℤ) : WithTop ℤ) := fun p hp => by
    unfold Profile.y; rw [rec_eps R]; exact Profile.yOn_eq hp
  have hp1u : ∀ q, VisibleGlueOn P (ell2 S m) q → q = p1 := fun q hq => lowest_unique hP hq hl
  by_cases hs : s = 1
  · subst hs
    rw [Profile.lam2_one] at hy ⊢
    exact ⟨p1, by omega, hl, hlE, hd1, fun _ _ h => absurd h (by omega), hy p1 hl⟩
  have hXne : Profile.lam2 (ell2 S m) R.s s ≠ ell2 S m := fun e => hs (hrange.2.2.1.1 e)
  by_cases hst' : s = Profile.depthAt (ell2 S m) R.s (mid2 P R.k 0)
  · have hX : Profile.lam2 (ell2 S m) R.s s = mid2 P R.k 0 := hrange.2.2.2.2 hst'
    have hvP := visibleGlueOn_of_visible (rec_visP R)
    have hvE := visibleGlueOn_of_visible (rec_visE R)
    have hmk : mid2 (P.take (R.k + 1) ++ R.D.dropLast) R.k 0 = mid2 P R.k 0 := by
      unfold mid2; rw [rec_ps_le R le_rfl, rec_ps_succ R hD2]
    rw [hmk] at hvE
    rw [hX] at hy ⊢
    exact ⟨R.k, le_rfl, hvP, hvE, R.cut.1.2, fun q hq _ => by rw [hp1u q hq]; exact hp1k,
      hy _ hvP⟩
  -- strictly between
  obtain ⟨X, hXdef⟩ : ∃ X, X = Profile.lam2 (ell2 S m) R.s s := ⟨_, rfl⟩
  rw [← hXdef] at hy hXne hrange ⊢
  have hXo : X % 2 = 1 := by rw [hXdef]; exact lam_odd hx2 _ _
  have hXk : X ≠ mid2 P R.k 0 := fun e => hst' (hrange.2.2.2.1 e)
  have hsg : ∀ e : Side, Profile.sign e = 1 ∨ Profile.sign e = -1 := by
    intro e; cases e <;> simp [Profile.sign]
  have hX1 : min (ell2 S m) (mid2 P R.k 0) < X := by
    have h1 := hrange.1; have h2 := hrange.2.1
    rcases hsg R.s with h | h <;> rw [h] at h1 h2 hb <;> omega
  have hX2 : X < max (ell2 S m) (mid2 P R.k 0) := by
    have h1 := hrange.1; have h2 := hrange.2.1
    rcases hsg R.s with h | h <;> rw [h] at h1 h2 hb <;> omega
  have hpos : 0 < Profile.sign R.s * (X - ell2 S m) := by
    have h1 := hrange.1
    rcases hsg R.s with h | h <;> rw [h] at h1 ⊢ <;> omega
  obtain ⟨g, hg, hpg, hgk⟩ := key_between hP htop hx2 hl (rec_visP R) hbeyond hXo hX1 hX2
  have hgE := claimU (rec_path R) hD2 hk (rec_D0 R) hp1k hx2 hlE (rec_visE R) hdirk hbeyond
    hXo hX1 hX2 hg hgk
  have htop' : ∀ i, i < P.length - 1 → ps P i 1 < ps P (P.length - 1) 1 :=
    fun i hi => htop i (by omega)
  have hl0 : ps P p1 0 + ps P (p1 + 1) 0 = ell2 S m := hl.2.1
  have hg0 : ps P g 0 + ps P (g + 1) 0 = X := hg.2.1
  obtain ⟨-, hdg⟩ := RepKey.after_visible (fun i => ps P i 0) (fun i => ps P i 1) _
    (adj_of_isPath hP) (inj_of_isPath hP (by omega)) htop' p1 g (vis_of_glueOn hP hx2 hl)
    (vis_of_glueOn hP hXo hg)
    (by
      show 0 < (ps P (p1 + 1) 0 - ps P p1 0) *
        ((ps P g 0 + ps P (g + 1) 0) - (ps P p1 0 + ps P (p1 + 1) 0))
      rw [hl0, hg0, hc1.1, add_sub_cancel_left]
      exact hpos)
  have hgh := horiz_of_odd hP (j := g) hg.1 (by rw [hg.2.1]; exact hXo)
  have hc10 := hc1.1
  refine ⟨g, by omega, hg, hgE, outputDir_of_coords (i := g) hg.1 (by omega) hgh.1,
    fun q hq _ => by rw [hp1u q hq]; exact hpg, hy g hg⟩

end Rec

end MW17.SPrep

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

theorem toTypedPath_head (S : System 2 Label) (P : List (PTile Label)) (hP : IsPath S P)
    (hne : P ≠ []) : (toTypedPath S P hP hne).head = tl P 0 := by
  cases P with
  | nil => exact absurd rfl hne
  | cons a l => rfl

/-- The `GrowsFrom` data are anchoring at `α` through the bonded tile of `α`. -/
theorem anchored_of_growsFrom {S : System 2 Label} {α : S.State} {P : List (PTile Label)}
    (hP : GrowsFrom S α P) :
    ∃ parent, Anchored S α parent (toTypedPath S P hP.1 hP.2.1) := by
  obtain ⟨q, t, hqt, hint⟩ := hP.2.2.2.1
  refine ⟨(q, t), ⟨hqt, ?_, hP.2.2.2.2, fun n hn => hP.2.2.1 n hn⟩⟩
  rw [toTypedPath_head]
  exact hint







end MW17.GrowsProduced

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

theorem lex_irrefl : ∀ l : List (WithTop ℤ), ¬ List.Lex (fun a b : WithTop ℤ => b < a) l l
  | [], h => by cases h
  | a :: l, h => by
    cases h with
    | cons h => exact lex_irrefl l h
    | rel h => exact lt_irrefl a h

theorem lex_asymm : ∀ l₁ l₂ : List (WithTop ℤ),
    List.Lex (fun a b : WithTop ℤ => b < a) l₁ l₂ →
      List.Lex (fun a b : WithTop ℤ => b < a) l₂ l₁ → False
  | [], _, h, h' => by cases h'
  | _ :: _, [], h, _ => by cases h
  | a :: l₁, b :: l₂, h, h' => by
    cases h with
    | cons h =>
      cases h' with
      | cons h' => exact lex_asymm _ _ h h'
      | rel h' => exact lt_irrefl _ h'
    | rel h =>
      cases h' with
      | cons h' => exact lt_irrefl _ h
      | rel h' => exact lt_asymm h h'

theorem lex_of_diff {β : Type*} {r : β → β → Prop} : ∀ (l₁ l₂ : List β) (i : ℕ),
    (∀ j < i, l₁[j]? = l₂[j]?) → ∀ a b, l₁[i]? = some a → l₂[i]? = some b → r a b →
      List.Lex r l₁ l₂
  | [], _, _, _, _, _, ha, _, _ => by simp at ha
  | _ :: _, [], _, _, _, _, _, hb, _ => by simp at hb
  | x :: l₁, y :: l₂, 0, _, a, b, ha, hb, hr => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
    subst ha hb
    exact List.Lex.rel hr
  | x :: l₁, y :: l₂, i + 1, h, a, b, ha, hb, hr => by
    have hxy : x = y := by simpa using h 0 (by omega)
    subst hxy
    exact List.Lex.cons (lex_of_diff l₁ l₂ i (fun j hj => by simpa using h (j + 1) (by omega))
      a b (by simpa using ha) (by simpa using hb) hr)

/-! ## Key entries -/

omit [DecidableEq Label] in
theorem key_get0 (x2 : ℤ) (w : ℕ) (P : List (PTile Label)) :
    (key x2 w P)[0]? = some (y x2 P 1) := by
  simp [key]

omit [DecidableEq Label] in
theorem key_get1 (x2 : ℤ) (w : ℕ) (P : List (PTile Label)) :
    (key x2 w P)[1]? = some (code (eps x2 P)) := by
  simp [key]

omit [DecidableEq Label] in
theorem key_get (x2 : ℤ) {w r : ℕ} (P : List (PTile Label)) (hr2 : 2 ≤ r) (hrw : r ≤ w) :
    (key x2 w P)[r]? = some (y x2 P r) := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
  simp [key, List.getElem?_range (show q < w - 1 by omega)]

/-- A live path is never strictly earlier than the first live path. -/
theorem not_live {S : System 2 Label} {m : ℕ+} {x2 : ℤ} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop} {α : RawAssembly 2 (GluePort Label)}
    {L Q : List (PTile Label)} (hL : MinDepth.IsFirst x2 w tie (MinDepth.Live S m α) L)
    (hQ : Q ∈ MinDepth.Live S m α) (hb : KeyBefore x2 w Q L) : False := by
  by_cases hQL : Q = L
  · subst hQL; exact lex_irrefl _ hb
  · rcases hL.2 Q hQ hQL with h | ⟨h, -⟩
    · exact lex_asymm _ _ h hb
    · unfold KeyBefore at hb; rw [h] at hb; exact lex_irrefl _ hb

omit [DecidableEq Label] in
/-- **First strict profile entry.** -/
theorem keyBefore_of_profile {x2 : ℤ} {w t : ℕ} {P L Q : List (PTile Label)} (htw : t ≤ w)
    (hLP : InClass x2 P t L) {r : ℕ} (hr1 : 1 ≤ r) (hrt : r ≤ t)
    (heq : ∀ s, 1 ≤ s → s < r → y x2 Q s = y x2 P s) (heps : 2 ≤ r → eps x2 Q = eps x2 P)
    (hlt : y x2 P r < y x2 Q r) : KeyBefore x2 w Q L := by
  unfold KeyBefore
  have hL : ∀ s, 1 ≤ s → s ≤ t → y x2 L s = y x2 P s := hLP.2
  by_cases hr : r = 1
  · subst hr
    refine lex_of_diff _ _ 0 (fun j hj => absurd hj (by omega)) _ _ (key_get0 x2 w Q)
      (key_get0 x2 w L) ?_
    show y x2 L 1 < y x2 Q 1
    rw [hL 1 le_rfl hrt]; exact hlt
  · refine lex_of_diff _ _ r ?_ _ _ (key_get x2 Q (by omega) (by omega))
      (key_get x2 L (by omega) (by omega)) ?_
    · intro j hj
      rcases j with _ | _ | j
      · rw [key_get0, key_get0, heq 1 le_rfl (by omega), hL 1 le_rfl (by omega)]
      · rw [key_get1, key_get1, heps (by omega), hLP.1]
      · rw [key_get x2 Q (by omega) (by omega), key_get x2 L (by omega) (by omega),
          heq (j + 2) (by omega) hj, hL (j + 2) (by omega) (by omega)]
    · show y x2 L r < y x2 Q r
      rw [hL r hr1 hrt]; exact hlt

/-! ## Bounds for `y` -/

omit [DecidableEq Label] in
theorem le_yOn {P : List (PTile Label)} {X c : ℤ}
    (h : ∀ j, j + 1 < P.length → mid2 P j 0 = X → c ≤ mid2 P j 1) :
    ((c : ℤ) : WithTop ℤ) ≤ yOn P X := by
  by_cases hex : ∃ i, VisibleGlueOn P X i
  · obtain ⟨i, hi⟩ := hex
    rw [yOn_eq hi]; exact WithTop.coe_le_coe.2 (h i hi.1 hi.2.1)
  · rw [yOn_eq_top hex]; exact le_top

omit [DecidableEq Label] in
theorem lt_yOn {P : List (PTile Label)} {X c : ℤ}
    (h : ∀ j, j + 1 < P.length → mid2 P j 0 = X → c < mid2 P j 1) :
    ((c : ℤ) : WithTop ℤ) < yOn P X := by
  by_cases hex : ∃ i, VisibleGlueOn P X i
  · obtain ⟨i, hi⟩ := hex
    rw [yOn_eq hi]; exact WithTop.coe_lt_coe.2 (h i hi.1 hi.2.1)
  · rw [yOn_eq_top hex]; exact WithTop.coe_lt_top c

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

omit [DecidableEq Label] in
theorem mid2_prefix {F T : List (PTile Label)} {i : ℕ} (hi : i + 1 < F.length) :
    mid2 (F ++ T) i = mid2 F i := by
  unfold mid2; rw [ps_prefix (by omega), ps_prefix hi]

theorem isPath_prefix {S : System 2 Label} {F T : List (PTile Label)} (hE : IsPath S (F ++ T)) :
    IsPath S F := by
  refine ⟨fun i hi => ?_, fun i j hi hj h => ?_⟩
  · have := hE.1 i (by simp; omega)
    rwa [tl_prefix (by omega), tl_prefix hi] at this
  · apply hE.2 i j (by simp; omega) (by simp; omega)
    rwa [ps_prefix hi, ps_prefix hj]

theorem grows_prefix {S : System 2 Label} {α : S.State} {F E : List (PTile Label)}
    (hE : GrowsFrom S α E) (hFE : F <+: E) (hF : F ≠ []) : GrowsFrom S α F := by
  obtain ⟨T, rfl⟩ := hFE
  obtain ⟨hp, -, hvac, ⟨q, t', hq, hint⟩, hts⟩ := hE
  refine ⟨isPath_prefix hp, hF, fun a ha => hvac a (List.mem_append_left _ ha),
    ⟨q, t', hq, ?_⟩, fun a ha => hts a (List.mem_append_left _ ha)⟩
  rwa [tl_prefix (List.length_pos_of_ne_nil hF)] at hint

omit [DecidableEq Label] in
theorem low_prefix {m : ℕ+} {F E : List (PTile Label)} (hE : NowhereHSuccessful m E)
    (hFE : F <+: E) : NowhereHSuccessful m F :=
  fun a ha => hE a (hFE.subset ha)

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

theorem splice_live {S : System 2 Label} {m : ℕ+} {α : RawAssembly 2 (GluePort Label)}
    {F Y : List (PTile Label)} {v b : ℕ}
    (hF : GrowsFrom S S.seedState F) (hlow : NowhereHSuccessful m F)
    (hFα : ∀ a ∈ F, α a.1 = some a.2) (hY : Y ∈ MinDepth.Live S m α) (hv : v < F.length)
    (hb : b < Y.length) (hpos : ps Y b = ps F v)
    (hdisj : ∀ y a, b < y → y < Y.length → a ≤ v → ps Y y ≠ ps F a) :
    F.take (v + 1) ++ Y.drop (b + 1) ∈ MinDepth.Live S m α := by
  have heq : tl Y b = tl F v := tile_eq_of_pos hY.2 hb (hFα _ (SP.tl_mem hv)) hpos
  refine ⟨SP.sp_mem_PU hF hlow hY.1 hv hb heq hdisj, ?_⟩
  rintro ⟨a, ha, t, hat, hne⟩
  rcases List.mem_append.1 ha with h | h
  · rw [hFα a (List.mem_of_mem_take h)] at hat
    exact hne (Option.some.inj hat).symm
  · exact hY.2 ⟨a, List.mem_of_mem_drop h, t, hat, hne⟩

/-- The replayed assembly holds the tiles of the replayed prefix. -/
theorem replayAsm_of_lt {S : System 2 Label} {α : RawAssembly 2 (GluePort Label)}
    {E : List (PTile Label)} (hE : IsPath S E) {r : ℕ} (hr : r < (replayed α E).length) :
    replayAsm α E (ps E r) = some (tl E r).2 := by
  obtain ⟨T, hT⟩ := replayed_prefix α E
  have htl : tl E r = tl (replayed α E) r :=
    calc tl E r = tl (replayed α E ++ T) r := by rw [hT]
      _ = tl (replayed α E) r := tl_prefix hr
  have hmem : tl E r ∈ replayed α E := by rw [htl]; exact SP.tl_mem hr
  have hps : ps E r = (tl E r).1 := rfl
  unfold replayAsm
  rcases hα : α (ps E r) with _ | x
  · simp only
    rw [hps]
    have hFp : IsPath S (replayed α E) := by
      have hE' : IsPath S (replayed α E ++ T) := by rw [hT]; exact hE
      exact isPath_prefix hE'
    exact TypedWord.asm_of_mem (GrowsProduced.nodup_positions hFp) hmem
  · simp only
    rcases replayed_agree α E _ hmem with h | h
    · rw [← hps, hα] at h; cases h
    · rw [← hps, hα] at h; exact h

theorem tile_eq_replay {S : System 2 Label} {α : RawAssembly 2 (GluePort Label)}
    {E Y : List (PTile Label)} (hE : IsPath S E) (hY : ¬ ConflictsWith Y (replayAsm α E))
    {r j : ℕ} (hr : r < (replayed α E).length) (hj : j < Y.length) (hpos : ps Y j = ps E r) :
    tl Y j = tl E r :=
  tile_eq_of_pos hY hj (replayAsm_of_lt hE hr) hpos

/-! ## `y` and lowest glues -/

omit [DecidableEq Label] in
theorem yOn_le_glue {P : List (PTile Label)} {X : ℤ} {j : ℕ} (hj : j + 1 < P.length)
    (hjX : mid2 P j 0 = X) : yOn P X ≤ ((mid2 P j 1 : ℤ) : WithTop ℤ) := by
  obtain ⟨g, hg⟩ := ClaimU.exists_visibleGlueOn hj hjX
  rw [yOn_eq hg]
  exact WithTop.coe_le_coe.2 (SPrep.lowest_le hg hj hjX)

omit [DecidableEq Label] in
theorem glueOn_of_yOn {P : List (PTile Label)} {X : ℤ} {g : ℕ} (hg : g + 1 < P.length)
    (hgX : mid2 P g 0 = X) (hy : yOn P X = ((mid2 P g 1 : ℤ) : WithTop ℤ)) :
    VisibleGlueOn P X g := by
  refine ⟨hg, hgX, fun j hj _ hjX hlt => ?_⟩
  have h1 := yOn_le_glue hj hjX
  rw [hy] at h1
  exact absurd (WithTop.coe_le_coe.1 h1) (not_le.2 hlt)

omit [DecidableEq Label] in
theorem depth_pos {x2 X : ℤ} {e : Side} (hb : 0 < Profile.sign e * (X - x2)) :
    1 ≤ Profile.depthAt x2 e X := by
  unfold Profile.depthAt
  omega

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
import Lemmas.SKey
-/
/- Source Lemmas.SStmt; source SHA256 17a18ecd4a789ed6c4e8e439c464d3d54cccf1b889d15e5e3d8aaa432c92ab46 -/
section
set_option autoImplicit false


/-!
# F16: the data of Lemma S (ANSWER-d8 §6), as Prop structures

`SCommon`: the hypotheses on `P`, its record `R`, the first live path `L` and the live path `Y`
(with the replay of `E = P[0..k] D°` over `α` stopping).  `SEarlier`: the earlier record
`(P', R')` with its replayed prefix `F'`, which meets the stop cell.  `OrientEntry`/`LineEntry`:
the entry of (S-ii).  `Case2Data`/`Case1Data`: the two outcomes of the last-contact analysis.
Statements only; the proofs are the modules `SOrient`, `SSetup`, `SCase1`, `SCase2`, `LemmaS`.
-/

namespace MW17.LemmaS

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry MW17 MW17.Profile

variable {Label : Type*} [DecidableEq Label]



/-- The depth `t_P`: `λ^ε_t` is the line of glue `k`. -/
noncomputable def tdep {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) : ℕ :=
  depthAt (ell2 S m) R.s (mid2 P R.k 0)

/-- Hypotheses of Lemma S on `P`, `R`, `L`, `Y`, and the stopped replay of `E` over `α`. -/
structure SCommon (S : System 2 Label) (m : ℕ+) (α : RawAssembly 2 (GluePort Label)) (w : ℕ)
    (tie : List (PTile Label) → List (PTile Label) → Prop) (L P : List (PTile Label))
    (R : Record S m P) (Y : List (PTile Label)) : Prop where
  below : ∀ q, S.seed q ≠ none → q 1 < hHeight m
  first : MinDepth.IsFirst (ell2 S m) w tie (MinDepth.Live S m α) L
  tw : tdep R ≤ w
  inclass : InClass (ell2 S m) P (tdep R) L
  live : Y ∈ MinDepth.Live S m α
  pre : ∀ i, i ≤ R.k → tl Y i = tl P i
  succ : ps Y (R.k + 1) = ps R.D 0
  vis : Visible Y R.k
  yclass : InClass (ell2 S m) P (tdep R) Y
  stop : (replayed α (Epre R)).length < (Epre R).length
  comp : ¬ ConflictsWith Y (replayAsm α (Epre R))

/-- The earlier record `R'` of `P'`, its replayed prefix `F'` (contained in `α`, containing
`E'[0..k'+1]`) and the stop cell of `E` lying on `F'`. -/
structure SEarlier (S : System 2 Label) (m : ℕ+) (α : RawAssembly 2 (GluePort Label))
    (E : List (PTile Label)) {P' : List (PTile Label)} (R' : Record S m P')
    (F' : List (PTile Label)) : Prop where
  pre : F' <+: Epre R'
  inα : ∀ a, a ∈ F' → α a.1 = some a.2
  len : R'.k + 2 ≤ F'.length
  cell : ∃ i, i < F'.length ∧ ps F' i = ps E (replayed α E).length

/-- (S-ii), orientation entry: `y_1` agrees, `P'` goes east (`+`), `P` goes west (`-`). -/
def OrientEntry {S : System 2 Label} {m : ℕ+} {P P' : List (PTile Label)}
    (R : Record S m P) (R' : Record S m P') : Prop :=
  y (ell2 S m) P' 1 = y (ell2 S m) P 1 ∧ R'.s = .plus ∧ R.s = .minus

/-- (S-ii), line entry `y_{s1}`: keys agree before it, `P'` strictly larger there. -/
def LineEntry {S : System 2 Label} {m : ℕ+} {P P' : List (PTile Label)}
    (R : Record S m P) (R' : Record S m P') (s1 : ℕ) : Prop :=
  1 ≤ s1 ∧ s1 ≤ tdep R ∧ s1 ≤ tdep R' ∧ (2 ≤ s1 → R'.s = R.s) ∧
    (∀ s, 1 ≤ s → s < s1 → y (ell2 S m) P' s = y (ell2 S m) P s) ∧
    y (ell2 S m) P s1 < y (ell2 S m) P' s1

/-- Case (2) of the last-contact analysis: `b` is the last index of `Y` on a cell of `F'`
(`ps Y b = ps F' v`), and `b` is after the lowest glue `p ≤ k` of `P` on the line `λ^ε_{s1}`. -/
def Case2Data {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} (R : Record S m P)
    (F' Y : List (PTile Label)) (s1 : ℕ) : Prop :=
  ∃ b v : ℕ, v < F'.length ∧ b < Y.length ∧ ps Y b = ps F' v ∧
    (∀ y a, b < y → y < Y.length → a < F'.length → ps Y y ≠ ps F' a) ∧
    ∃ p, p ≤ R.k ∧ VisibleGlueOn P (Profile.lam2 (ell2 S m) R.s s1) p ∧ p < b

/-- Case (1) of the last-contact analysis: `Y_j = E_r` with `p < r < u ≤ c`, no later cell of
`Y` on `E[p..u]`, and the tail leaves `E` at `r` on the `ε`-turn side
(`σ = sign ε`; the turn index of `E_{r+1}` is below that of `Y_{j+1}` iff `σ = 1`). -/
def Case1Data {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} (R : Record S m P)
    (α : RawAssembly 2 (GluePort Label)) (Y : List (PTile Label)) : Prop :=
  ∃ p u r j : ℕ, p ≤ R.k ∧ p < r ∧ r < u ∧ u ≤ (replayed α (Epre R)).length ∧
    j + 1 < Y.length ∧ ps Y j = ps (Epre R) r ∧
    (∀ j', j < j' → j' < Y.length → ∀ i, p ≤ i → i ≤ u → ps Y j' ≠ ps (Epre R) i) ∧
    (tauIndex (ps (Epre R) (r - 1) - ps (Epre R) r) (ps (Epre R) (r + 1) - ps (Epre R) r) <
        tauIndex (ps (Epre R) (r - 1) - ps (Epre R) r) (ps Y (j + 1) - ps (Epre R) r) ↔
      Profile.sign R.s = 1)

end MW17.LemmaS

end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.SStmt
-/
/- Source Lemmas.CombStmt; source SHA256 c616c89d052d511fff4b129d456188bf4d0e18625210746a60149959d6a59f5c -/
section
set_option autoImplicit false


/-!
# F17: the statements of Lemmas REPLAY, T, N, S as Props (the inputs of Theorem C)

Statements only (no proofs).  `StmtReplay`, `StmtT`, `StmtN`, `StmtS` are exactly the statements
of `replay_ok`, `lemma_T`, `lemma_N`, `lemma_S` (ANSWER-d8 S26, S10, S11, S12).
-/

namespace MW17.Comb

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry MW17 MW17.Profile MW17.LemmaS

variable {Label : Type*} [DecidableEq Label]

/-- `X° = P[0..k] D_0 X[q+2..]` of Lemma N. -/
def Xnorm {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} (R : Record S m P)
    (X : List (PTile Label)) (q : ℕ) : List (PTile Label) :=
  P.take (R.k + 1) ++ R.D.take 1 ++ X.drop (q + 2)

/-- S26 (REPLAY): the replayed prefix of a low path growing from the seed, over a low producible
assembly, gives a low producible assembly. -/
def StmtReplay (S : System 2 Label) (m : ℕ+) : Prop :=
  S.TemperatureOne → (∀ q, S.seed q ≠ none → q 1 < hHeight m) →
  ∀ {α : S.State}, S.Producible α → (∀ p ∈ α.1.support, p 1 < hHeight m) →
    ∀ {E : List (PTile Label)}, GrowsFrom S S.seedState E → NowhereHSuccessful m E →
      ∃ β : S.State, S.Producible β ∧ β.1 = replayAsm α.1 E ∧ ∀ p ∈ β.1.support, p 1 < hHeight m

/-- S10 (Lemma T). -/
def StmtT (S : System 2 Label) (m : ℕ+) : Prop :=
  (∀ q, S.seed q ≠ none → q 1 < hHeight m) →
  ∀ {P : List (PTile Label)} (R : Record S m P) {X : List (PTile Label)},
    HSuccessful S m X → (∀ i, i ≤ R.k → tl X i = tl P i) → ps X (R.k + 1) = ps R.D 0 →
    Visible X R.k → y (ell2 S m) X 1 = y (ell2 S m) P 1 →
    ConflictsWith X (TypedWord.asm (Epre R))

/-- S11 (Lemma N). -/
def StmtN (S : System 2 Label) (m : ℕ+) : Prop :=
  (∀ q, S.seed q ≠ none → q 1 < hHeight m) →
  ∀ {α : RawAssembly 2 (GluePort Label)} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop} {L P : List (PTile Label)}
    (R : Record S m P),
    MinDepth.IsFirst (ell2 S m) w tie (MinDepth.Live S m α) L →
    P ∈ MinDepth.Live S m α → tdep R ≤ w → InClass (ell2 S m) P (tdep R) L →
    R.k + 2 ≤ (replayed α (Epre R)).length →
    ∀ {X : List (PTile Label)}, X ∈ MinDepth.Live S m (replayAsm α (Epre R)) →
    InClass (ell2 S m) P (tdep R) X →
    ∃ q, q + 1 < X.length ∧ tl X q = tl P R.k ∧ tl X (q + 1) = tl R.D 0 ∧
      (∀ i, q + 2 ≤ i → i < X.length → ∀ j, j ≤ R.k → ps X i ≠ ps P j) ∧
      Xnorm R X q ∈ MinDepth.Live S m (replayAsm α (Epre R)) ∧
      (∀ i, i ≤ R.k → tl (Xnorm R X q) i = tl P i) ∧
      ps (Xnorm R X q) (R.k + 1) = ps R.D 0 ∧
      Visible (Xnorm R X q) R.k ∧
      InClass (ell2 S m) P (tdep R) (Xnorm R X q)

/-- S12 (Lemma S), the whole statement (`hbelow` is the field `below` of `SCommon`): the three entries of (S-ii) are contradictory. -/
def StmtS (S : System 2 Label) (m : ℕ+) : Prop :=
  ∀ {α : RawAssembly 2 (GluePort Label)} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop} {L P : List (PTile Label)}
    (R : Record S m P) {Y : List (PTile Label)} {P' : List (PTile Label)} (R' : Record S m P')
    {F' : List (PTile Label)},
    SCommon S m α w tie L P R Y → SEarlier S m α (Epre R) R' F' →
    (OrientEntry R R' ∨ ∃ s1, LineEntry R R' s1) → False

end MW17.Comb

end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.CombStmt
import Lemmas.SPrep
import Lemmas.SKey
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.RelClasses
-/
/- Source Lemmas.Combination; source SHA256 013914ba29a4313a15ea60ae13bfed1a2cd9cf2f5df67ef8d55d2850ed654b35 -/
section
set_option autoImplicit false


namespace MW17.Comb

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry
open MW17 MW17.Profile MW17.LemmaS

variable {Label : Type*} [DecidableEq Label]

noncomputable section

open Classical

abbrev Path (Label : Type*) := List (PTile Label)
abbrev Raw (Label : Type*) := RawAssembly 2 (GluePort Label)

/-! ## 1. Fixed records and a uniform key width -/

/-- The fixed record chosen from `hrec`. -/
def recOf {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (P : Path Label) (hP : HSuccessful S m P) : Record S m P :=
  Classical.choice (hrec P hP)

/-- Total record data, with a dummy value off `PU`. -/
def recData {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P)) :
    Path Label → Side × ℕ × Path Label := fun P =>
  if hP : HSuccessful S m P then
    let R := recOf hrec P hP
    (R.s, R.k, R.D)
  else
    (.plus, 0, [])

@[simp] theorem recData_of_hsucc {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    {P : Path Label} (hP : HSuccessful S m P) :
    recData hrec P =
      ((recOf hrec P hP).s, (recOf hrec P hP).k, (recOf hrec P hP).D) := by
  simp only [recData, dif_pos hP]

@[simp] theorem recPrefix_of_hsucc {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    {P : Path Label} (hP : HSuccessful S m P) :
    MinDepth.recPrefix (recData hrec) P = Epre (recOf hrec P hP) := by
  simp [MinDepth.recPrefix, Epre, recData, hP]

@[simp] theorem depth_of_hsucc {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    {P : Path Label} (hP : HSuccessful S m P) :
    MinDepth.depth (ell2 S m) (recData hrec) P = tdep (recOf hrec P hP) := by
  simp [MinDepth.depth, tdep, recData, hP]





/-- Maximum chosen record depth over the finite set `PU`. -/
def keyWidth {S : System 2 Label} {m : ℕ+}
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P)) : ℕ :=
  hfin.toFinset.sup fun P =>
    if hP : HSuccessful S m P then tdep (recOf hrec P hP) else 0

theorem depth_le_keyWidth {S : System 2 Label} {m : ℕ+}
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    {P : Path Label} (hP : HSuccessful S m P) :
    tdep (recOf hrec P hP) ≤ keyWidth hfin hrec := by
  have hm : P ∈ hfin.toFinset := by simpa using hP
  have hs := Finset.le_sup
    (f := fun Q => if hQ : HSuccessful S m Q then tdep (recOf hrec Q hQ) else 0) hm
  simpa [keyWidth, hP] using hs

/-! ## 2. The order used by `MIN-DEPTH` -/

private theorem lexRev_trans {a b c : List (WithTop ℤ)}
    (hab : List.Lex (fun x y : WithTop ℤ => y < x) a b)
    (hbc : List.Lex (fun x y : WithTop ℤ => y < x) b c) :
    List.Lex (fun x y : WithTop ℤ => y < x) a c := by
  exact List.lex_trans (fun h₁ h₂ => h₂.trans h₁) hab hbc

/-- Trichotomy of reverse lexicographic order on equal-length lists. -/
private theorem lexRev_trichotomy :
    ∀ (a b : List (WithTop ℤ)), a.length = b.length →
      a = b ∨
      List.Lex (fun x y : WithTop ℤ => y < x) a b ∨
      List.Lex (fun x y : WithTop ℤ => y < x) b a
  | [], [], _ => Or.inl rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
      have hlen : xs.length = ys.length := by simpa using h
      rcases lt_trichotomy x y with hxy | hxy | hyx
      · exact Or.inr (Or.inr (List.Lex.rel hxy))
      · subst y
        rcases lexRev_trichotomy xs ys hlen with e | h | h
        · exact Or.inl (congrArg (List.cons x) e)
        · exact Or.inr (Or.inl (List.Lex.cons h))
        · exact Or.inr (Or.inr (List.Lex.cons h))
      · exact Or.inr (Or.inl (List.Lex.rel hyx))

private theorem keyBefore_trans {x2 : ℤ} {w : ℕ} {P Q R : Path Label}
    (hPQ : KeyBefore x2 w P Q) (hQR : KeyBefore x2 w Q R) :
    KeyBefore x2 w P R := by
  unfold KeyBefore at hPQ hQR ⊢
  exact lexRev_trans hPQ hQR

private theorem key_trichotomy (x2 : ℤ) (w : ℕ) (P Q : Path Label) :
    key x2 w P = key x2 w Q ∨ KeyBefore x2 w P Q ∨ KeyBefore x2 w Q P := by
  apply lexRev_trichotomy
  rw [key_length, key_length]



private theorem before_trans {x2 : ℤ} {w : ℕ} {P Q R : Path Label}
    (hPQ : Before x2 w WellOrderingRel P Q)
    (hQR : Before x2 w WellOrderingRel Q R) :
    Before x2 w WellOrderingRel P R := by
  rcases hPQ with hPQ | ⟨ePQ, tPQ⟩
  · rcases hQR with hQR | ⟨eQR, _⟩
    · exact Or.inl (keyBefore_trans hPQ hQR)
    · left
      unfold KeyBefore at hPQ ⊢
      rwa [← eQR]
  · rcases hQR with hQR | ⟨eQR, tQR⟩
    · left
      unfold KeyBefore at hQR ⊢
      rwa [ePQ]
    · exact Or.inr ⟨ePQ.trans eQR, _root_.trans tPQ tQR⟩

private theorem before_total {x2 : ℤ} {w : ℕ} {P Q : Path Label} (hne : P ≠ Q) :
    Before x2 w WellOrderingRel P Q ∨ Before x2 w WellOrderingRel Q P := by
  rcases key_trichotomy x2 w P Q with e | h | h
  · rcases trichotomous_of WellOrderingRel P Q with h | h | h
    · exact Or.inl (Or.inr ⟨e, h⟩)
    · exact absurd h hne
    · exact Or.inr (Or.inr ⟨e.symm, h⟩)
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)

/-- A finite nonempty set has a first element for any strict total relation. -/
private theorem finset_first {α : Type*} (r : α → α → Prop)
    (htrans : ∀ {a b c}, r a b → r b c → r a c)
    (htri : ∀ a b, r a b ∨ a = b ∨ r b a) :
    ∀ (s : Finset α), s.Nonempty →
      ∃ a ∈ s, ∀ b ∈ s, b ≠ a → r a b := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro h; simp at h
  | insert a s ha ih =>
      intro h
      by_cases hs : s.Nonempty
      · obtain ⟨b, hb, hfirst⟩ := ih hs
        rcases htri a b with hab | hab | hba
        · refine ⟨a, by simp, ?_⟩
          intro c hc hca
          rcases (by simpa using hc : c = a ∨ c ∈ s) with rfl | hcs
          · exact (hca rfl).elim
          · by_cases hcb : c = b
            · subst c; exact hab
            · exact htrans hab (hfirst c hcs hcb)
        · subst a
          refine ⟨b, by simp [hb], ?_⟩
          intro c hc hcb
          rcases (by simpa using hc : c = b ∨ c ∈ s) with rfl | hcs
          · exact (hcb rfl).elim
          · exact hfirst c hcs hcb
        · refine ⟨b, by simp [hb], ?_⟩
          intro c hc hcb
          rcases (by simpa using hc : c = a ∨ c ∈ s) with rfl | hcs
          · exact hba
          · exact hfirst c hcs hcb
      · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst s
        refine ⟨a, by simp, ?_⟩
        intro b hb hba
        have : b = a := by simpa using hb
        exact (hba this).elim

private theorem finite_first {x2 : ℤ} {w : ℕ} {A : Set (Path Label)}
    (hA : A.Finite) (hne : A.Nonempty) :
    ∃ L, MinDepth.IsFirst x2 w WellOrderingRel A L := by
  classical
  have hne' : hA.toFinset.Nonempty := by simpa using hne
  obtain ⟨L, hL, hfirst⟩ := finset_first
    (Before x2 w WellOrderingRel)
    (fun h₁ h₂ => before_trans h₁ h₂)
    (fun P Q => by
      by_cases e : P = Q
      · exact Or.inr (Or.inl e)
      · rcases before_total (x2 := x2) (w := w) e with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h))
    hA.toFinset hne'
  refine ⟨L, ?_, ?_⟩
  · simpa using hL
  · intro Q hQ hneQL
    exact hfirst Q (by simpa using hQ) hneQL

/-! ## 3. `pick`: existence and specification -/

private theorem live_finite {S : System 2 Label} {m : ℕ+}
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (α : Raw Label) : (MinDepth.Live S m α).Finite :=
  hfin.subset fun _ h => h.1

private theorem cand_finite {S : System 2 Label} {m : ℕ+} {x2 : ℤ}
    {rec : Path Label → Side × ℕ × Path Label}
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (α : Raw Label) (L : Path Label) :
    (MinDepth.Cand S m x2 rec α L).Finite :=
  (live_finite hfin α).subset fun _ h => h.1

private theorem first_live_exists {S : System 2 Label} {m : ℕ+} {x2 : ℤ} {w : ℕ}
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    {α : Raw Label} (hne : (MinDepth.Live S m α).Nonempty) :
    ∃ L, MinDepth.IsFirst x2 w WellOrderingRel (MinDepth.Live S m α) L :=
  finite_first (live_finite hfin α) hne

private theorem pick_exists_of_live {S : System 2 Label} {m : ℕ+} {x2 : ℤ} {w : ℕ}
    {rec : Path Label → Side × ℕ × Path Label}
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    {α : Raw Label} (hne : (MinDepth.Live S m α).Nonempty) :
    ∃ P L,
      MinDepth.pick S m x2 w WellOrderingRel rec α = some P ∧
      MinDepth.IsFirst x2 w WellOrderingRel (MinDepth.Live S m α) L ∧
      P ∈ MinDepth.Cand S m x2 rec α L ∧
      ∀ Q ∈ MinDepth.Cand S m x2 rec α L,
        MinDepth.depth x2 rec P ≤ MinDepth.depth x2 rec Q := by
  classical
  have hf : ∃ L, MinDepth.IsFirst x2 w WellOrderingRel (MinDepth.Live S m α) L :=
    first_live_exists hfin hne
  have hLcand : hf.choose ∈ MinDepth.Cand S m x2 rec α hf.choose :=
    ⟨hf.choose_spec.1, inClass_refl x2 hf.choose (MinDepth.depth x2 rec hf.choose)⟩
  have hcf : (MinDepth.Cand S m x2 rec α hf.choose).Finite :=
    cand_finite hfin α hf.choose
  obtain ⟨P, hPcand, hPmin⟩ := Set.exists_min_image
    (MinDepth.Cand S m x2 rec α hf.choose)
    (MinDepth.depth x2 rec) hcf ⟨hf.choose, hLcand⟩
  have hm : ∃ P ∈ MinDepth.Cand S m x2 rec α hf.choose,
      ∀ Q ∈ MinDepth.Cand S m x2 rec α hf.choose,
        MinDepth.depth x2 rec P ≤ MinDepth.depth x2 rec Q :=
    ⟨P, hPcand, hPmin⟩
  refine ⟨hm.choose, hf.choose, ?_, hf.choose_spec, hm.choose_spec.1, hm.choose_spec.2⟩
  unfold MinDepth.pick
  rw [dif_pos hf, dif_pos hm]

private theorem pick_spec_of_eq_some {S : System 2 Label} {m : ℕ+} {x2 : ℤ} {w : ℕ}
    {rec : Path Label → Side × ℕ × Path Label} {α : Raw Label} {P : Path Label}
    (hpick : MinDepth.pick S m x2 w WellOrderingRel rec α = some P) :
    ∃ L,
      MinDepth.IsFirst x2 w WellOrderingRel (MinDepth.Live S m α) L ∧
      P ∈ MinDepth.Cand S m x2 rec α L ∧
      ∀ Q ∈ MinDepth.Cand S m x2 rec α L,
        MinDepth.depth x2 rec P ≤ MinDepth.depth x2 rec Q := by
  classical
  unfold MinDepth.pick at hpick
  split at hpick
  next hf =>
    split at hpick
    next hm =>
      have e : hm.choose = P := Option.some.inj hpick
      subst P
      exact ⟨hf.choose, hf.choose_spec, hm.choose_spec.1, hm.choose_spec.2⟩
    next _ => simp at hpick
  next _ => simp at hpick

/-! ## 4. The stage sequence and elementary monotonicity -/

abbrev Stage {S : System 2 Label} (m : ℕ+)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) : Raw Label :=
  MinDepth.stage S m (ell2 S m) w WellOrderingRel (recData hrec) n

abbrev PickAt {S : System 2 Label} (m : ℕ+)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) : Option (Path Label) :=
  MinDepth.pick S m (ell2 S m) w WellOrderingRel (recData hrec) (Stage m hrec w n)

abbrev LiveAt {S : System 2 Label} (m : ℕ+)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) : Set (Path Label) :=
  MinDepth.Live S m (Stage m hrec w n)

def SelectedAt {S : System 2 Label} (m : ℕ+)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) (P : Path Label) : Prop :=
  PickAt m hrec w n = some P

private theorem subconfig_refl (α : Raw Label) :
    Configuration.IsSubconfiguration α α := fun _ _ h => h

private theorem subconfig_trans {α β γ : Raw Label}
    (hαβ : Configuration.IsSubconfiguration α β)
    (hβγ : Configuration.IsSubconfiguration β γ) :
    Configuration.IsSubconfiguration α γ :=
  fun p t h => hβγ p t (hαβ p t h)

private theorem stage_sub_stage {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w : ℕ) {a b : ℕ} (hab : a ≤ b) :
    Configuration.IsSubconfiguration (Stage m hrec w a) (Stage m hrec w b) := by
  induction b, hab using Nat.le_induction with
  | base => exact subconfig_refl _
  | succ b _ ih =>
      exact subconfig_trans ih
        (MinDepth.stage_mono S m (ell2 S m) w WellOrderingRel (recData hrec) b)

private theorem conflicts_mono {P : Path Label} {α β : Raw Label}
    (hαβ : Configuration.IsSubconfiguration α β)
    (h : ConflictsWith P α) : ConflictsWith P β := by
  rcases h with ⟨a, ha, t, hat, hne⟩
  exact ⟨a, ha, t, hαβ a.1 t hat, hne⟩

private theorem live_of_later {S : System 2 Label} {m : ℕ+}
    {P : Path Label} {α β : Raw Label}
    (hαβ : Configuration.IsSubconfiguration α β)
    (hP : P ∈ MinDepth.Live S m β) : P ∈ MinDepth.Live S m α := by
  refine ⟨hP.1, ?_⟩
  intro hc
  exact hP.2 (conflicts_mono hαβ hc)

private theorem live_stage_mono {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w : ℕ) {a b : ℕ} (hab : a ≤ b) :
    LiveAt m hrec w b ⊆ LiveAt m hrec w a :=
  fun _ hP => live_of_later (stage_sub_stage hrec w hab) hP

/-! ## 5. Producible, low states realizing every stage -/

private theorem stage_state {S : System 2 Label} (htemp : S.TemperatureOne) {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (hRep : StmtReplay S m) (w : ℕ) :
    ∀ n, ∃ β : S.State,
      S.Producible β ∧ β.1 = Stage m hrec w n ∧
      ∀ p ∈ β.1.support, p 1 < hHeight m
  | 0 => by
      refine ⟨S.seedState, S.seed_producible, rfl, ?_⟩
      intro p hp
      exact hbelow p hp
  | n + 1 => by
      obtain ⟨β, hβprod, hβraw, hβlow⟩ := stage_state htemp hbelow hfin hrec hRep w n
      cases hpick : PickAt m hrec w n with
      | none =>
          refine ⟨β, hβprod, ?_, hβlow⟩
          simpa [Stage, PickAt, MinDepth.stage, hpick] using hβraw
      | some P =>
          obtain ⟨L, hfirst, hPcand, hleast⟩ :=
            pick_spec_of_eq_some (x2 := ell2 S m) (w := w)
              (rec := recData hrec) hpick
          have hP : HSuccessful S m P := hPcand.1.1
          have hE : GrowsFrom S S.seedState (MinDepth.recPrefix (recData hrec) P) := by
            rw [recPrefix_of_hsucc hrec hP]
            exact SPrep.rec_grows (recOf hrec P hP)
          have hElow : NowhereHSuccessful m (MinDepth.recPrefix (recData hrec) P) := by
            rw [recPrefix_of_hsucc hrec hP]
            exact (recOf hrec P hP).low
          obtain ⟨β', hβ'prod, hβ'raw, hβ'low⟩ :=
            hRep htemp hbelow hβprod hβlow hE hElow
          refine ⟨β', hβ'prod, ?_, hβ'low⟩
          calc
            β'.1 = replayAsm β.1 (MinDepth.recPrefix (recData hrec) P) := hβ'raw
            _ = replayAsm (Stage m hrec w n) (MinDepth.recPrefix (recData hrec) P) := by rw [hβraw]
            _ = Stage m hrec w (n + 1) := by
              simp [Stage, PickAt, MinDepth.stage, hpick]

/-! ## 6. The precise strong-induction invariant -/

/-- The witnesses selected by `pick` at stage `n`. -/
def SelectionData {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) (P : Path Label) : Prop :=
  ∃ L,
    MinDepth.IsFirst (ell2 S m) w WellOrderingRel (LiveAt m hrec w n) L ∧
    P ∈ MinDepth.Cand S m (ell2 S m) (recData hrec) (Stage m hrec w n) L ∧
    ∀ Q ∈ MinDepth.Cand S m (ell2 S m) (recData hrec) (Stage m hrec w n) L,
      MinDepth.depth (ell2 S m) (recData hrec) P ≤
        MinDepth.depth (ell2 S m) (recData hrec) Q

/-- Claim 1 for the path selected from stage `n`. -/
def ClaimOne {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) (P : Path Label) : Prop :=
  ConflictsWith P (Stage m hrec w (n + 1)) ∧
  (recData hrec P).2.1 + 2 ≤
    (replayed (Stage m hrec w n) (MinDepth.recPrefix (recData hrec) P)).length

/-- Claim 2 for the path selected from stage `n`. -/
def ClaimTwo {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) (P : Path Label) : Prop :=
  ∀ r, n + 1 ≤ r → ∀ X,
    X ∈ LiveAt m hrec w r →
    ¬ InClass (ell2 S m) P (MinDepth.depth (ell2 S m) (recData hrec) P) X

/-- Every occupied nonseed cell of stage `n` came from an earlier replayed prefix. -/
def Provenance {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) : Prop :=
  ∀ p t, Stage m hrec w n p = some t →
    S.seed p = some t ∨
    ∃ j < n, ∃ P,
      SelectedAt m hrec w j P ∧
      (p, t) ∈ replayed (Stage m hrec w j) (MinDepth.recPrefix (recData hrec) P)

/-- The paper's simultaneous induction: all earlier selections carry their first-path and
least-depth witnesses, Claim 1, Claim 2, and the current-stage provenance invariant. -/
def RunInv {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) : Prop :=
  (∀ j, j < n → ∀ P, SelectedAt m hrec w j P →
      SelectionData hrec w j P ∧ ClaimOne hrec w j P ∧ ClaimTwo hrec w j P) ∧
  Provenance hrec w n

/-! ## 6.1 Core-induction adapters -/

/-- Converse of `TypedWord.asm_of_mem`. -/
private theorem asm_eq_some_mem {F : Path Label} {p : Pos}
    {t : TileType 2 (GluePort Label)}
    (hnd : (TypedWord.positions F).Nodup)
    (h : TypedWord.asm F p = some t) : (p, t) ∈ F := by
  have _ := hnd
  exact TypedWord.mem_of_asm_eq_some h

private theorem exists_tl_eq_of_mem {a : PTile Label} :
    ∀ {F : Path Label}, a ∈ F → ∃ i, i < F.length ∧ tl F i = a
  | [], h => by simp at h
  | b :: F, h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨0, by simp, rfl⟩
      · obtain ⟨i, hi, hit⟩ := exists_tl_eq_of_mem h
        refine ⟨i + 1, by simp; omega, ?_⟩
        simpa [tl] using hit

private theorem tl_eq_of_prefix {F E : Path Label} (hFE : F <+: E)
    {i : ℕ} (hi : i < F.length) : tl E i = tl F i := by
  obtain ⟨T, hT⟩ := hFE
  calc
    tl E i = tl (F ++ T) i := by rw [hT]
    _ = tl F i := SKey.tl_prefix hi

private theorem replayed_isPath {S : System 2 Label} {α : Raw Label} {E : Path Label}
    (hE : IsPath S E) : IsPath S (replayed α E) := by
  obtain ⟨T, hT⟩ := replayed_prefix α E
  have h : IsPath S (replayed α E ++ T) := by
    rw [hT]
    exact hE
  exact SKey.isPath_prefix h

private theorem stage_succ_of_selected {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) {P : Path Label} (hs : SelectedAt m hrec w n P) :
    Stage m hrec w (n + 1) =
      replayAsm (Stage m hrec w n) (MinDepth.recPrefix (recData hrec) P) := by
  unfold SelectedAt at hs
  change
    (match PickAt m hrec w n with
      | none => Stage m hrec w n
      | some Q => replayAsm (Stage m hrec w n) (MinDepth.recPrefix (recData hrec) Q)) = _
  rw [hs]

private theorem stage_succ_of_none {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) (hpick : PickAt m hrec w n = none) :
    Stage m hrec w (n + 1) = Stage m hrec w n := by
  change
    (match PickAt m hrec w n with
      | none => Stage m hrec w n
      | some Q => replayAsm (Stage m hrec w n) (MinDepth.recPrefix (recData hrec) Q)) = _
  rw [hpick]

private theorem record_depth_le_width {S : System 2 Label} {m : ℕ+}
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w : ℕ) (hw : w = keyWidth hfin hrec) {P : Path Label}
    (hP : HSuccessful S m P) : tdep (recOf hrec P hP) ≤ w := by
  rw [hw]
  exact depth_le_keyWidth hfin hrec hP

private theorem replay_stops_of_conflict {S : System 2 Label} {α : Raw Label}
    {E Y : Path Label} (hE : IsPath S E)
    (hconf : ConflictsWith Y (TypedWord.asm E))
    (hcomp : ¬ ConflictsWith Y (replayAsm α E)) :
    (replayed α E).length < E.length := by
  by_contra hn
  have hge : E.length ≤ (replayed α E).length := Nat.le_of_not_gt hn
  obtain ⟨T, hT⟩ := replayed_prefix α E
  have hle : (replayed α E).length ≤ E.length := by
    have h := congrArg List.length hT
    rw [List.length_append] at h
    omega
  have heq : (replayed α E).length = E.length := Nat.le_antisymm hle hge
  rcases hconf with ⟨a, ha, t, hat, hne⟩
  have hmem : (a.1, t) ∈ E :=
    asm_eq_some_mem (GrowsProduced.nodup_positions hE) hat
  obtain ⟨r, hr, htl⟩ := exists_tl_eq_of_mem hmem
  have hrF : r < (replayed α E).length := by omega
  apply hcomp
  refine ⟨a, ha, t, ?_, hne⟩
  have hplace := SKey.replayAsm_of_lt hE hrF
  simpa [ps, htl] using hplace

private theorem replay_length_of_conflict {S : System 2 Label} {m : ℕ+}
    {P : Path Label} (R : Record S m P) {α : Raw Label}
    (hP : HSuccessful S m P) (hlive : ¬ ConflictsWith P α)
    (hconf : ConflictsWith P (replayAsm α (Epre R))) :
    R.k + 2 ≤ (replayed α (Epre R)).length := by
  by_contra hshort
  have hlen : (replayed α (Epre R)).length ≤ R.k + 1 := by omega
  rcases hconf with ⟨a, ha, t, hat, hne⟩
  unfold replayAsm at hat
  cases hα : α a.1 with
  | none =>
      simp only [hα] at hat
      have hFpath : IsPath S (replayed α (Epre R)) :=
        replayed_isPath (SPrep.rec_path R)
      have hmem : (a.1, t) ∈ replayed α (Epre R) :=
        asm_eq_some_mem (GrowsProduced.nodup_positions hFpath) hat
      obtain ⟨r, hr, htlF⟩ := exists_tl_eq_of_mem hmem
      have hrk : r ≤ R.k := by omega
      have htlP : tl P r = (a.1, t) :=
        calc
          tl P r = tl (Epre R) r := (SPrep.rec_tl_le R hrk).symm
          _ = tl (replayed α (Epre R)) r :=
            tl_eq_of_prefix (replayed_prefix α (Epre R)) hr
          _ = (a.1, t) := htlF
      obtain ⟨i, hi, htli⟩ := exists_tl_eq_of_mem ha
      have hir : i = r := by
        apply hP.1.1.2 i r hi (by have hk := SPrep.rec_kP R; omega)
        simp [ps, htli, htlP]
      subst i
      have hae : a = (a.1, t) := htli.symm.trans htlP
      have hatype : a.2 = t := congrArg Prod.snd hae
      exact hne hatype.symm
  | some x =>
      simp only [hα] at hat
      have hxt : x = t := by simpa using hat
      apply hlive
      refine ⟨a, ha, x, hα, ?_⟩
      intro hxa
      apply hne
      rw [← hxt]
      exact hxa

private theorem selected_replayed_held {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w : ℕ) {j r : ℕ} {P : Path Label}
    (hs : SelectedAt m hrec w j P) (hP : HSuccessful S m P)
    (hjr : j + 1 ≤ r) :
    ∀ a ∈ replayed (Stage m hrec w j) (MinDepth.recPrefix (recData hrec) P),
      Stage m hrec w r a.1 = some a.2 := by
  intro a ha
  obtain ⟨i, hi, htlF⟩ := exists_tl_eq_of_mem ha
  have hEpath : IsPath S (MinDepth.recPrefix (recData hrec) P) := by
    rw [recPrefix_of_hsucc hrec hP]
    exact SPrep.rec_path (recOf hrec P hP)
  have htlE : tl (MinDepth.recPrefix (recData hrec) P) i = a :=
    (tl_eq_of_prefix (replayed_prefix (Stage m hrec w j)
      (MinDepth.recPrefix (recData hrec) P)) hi).trans htlF
  have hhere : Stage m hrec w (j + 1) a.1 = some a.2 := by
    rw [stage_succ_of_selected hrec w j hs]
    have hplace := SKey.replayAsm_of_lt hEpath hi
    simpa [ps, htlE] using hplace
  exact (stage_sub_stage hrec w hjr) a.1 a.2 hhere

private theorem keyBefore_of_orientation {x2 : ℤ} {w t : ℕ}
    {P L Q : Path Label} (ht : 1 ≤ t) (hLP : InClass x2 P t L)
    (hy : y x2 Q 1 = y x2 P 1)
    (hQ : eps x2 Q = .plus) (hP : eps x2 P = .minus) :
    KeyBefore x2 w Q L := by
  unfold KeyBefore
  refine SKey.lex_of_diff (key x2 w Q) (key x2 w L) 1 ?_
    _ _ (SKey.key_get1 x2 w Q) (SKey.key_get1 x2 w L) ?_
  · intro j hj
    have hj0 : j = 0 := by omega
    subst j
    rw [SKey.key_get0, SKey.key_get0, hy, hLP.2 1 le_rfl ht]
  · show code (eps x2 L) < code (eps x2 Q)
    rw [hLP.1, hP, hQ]
    simp [code]

/-- Paper §8(a)--(d): an earlier selected record differs from the current one at an admissible
height/orientation entry in the direction required by Lemma S. -/
private theorem prior_entry {S : System 2 Label} {m : ℕ+}
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w : ℕ) (hw : w = keyWidth hfin hrec) {n j : ℕ}
    (hInv : RunInv hrec w n) (hj : j < n)
    {P P' : Path Label} (hs : SelectedAt m hrec w n P)
    (hP : HSuccessful S m P) (hsel : SelectionData hrec w n P)
    (hs' : SelectedAt m hrec w j P') (hP' : HSuccessful S m P') :
    OrientEntry (recOf hrec P hP) (recOf hrec P' hP') ∨
      ∃ s1, LineEntry (recOf hrec P hP) (recOf hrec P' hP') s1 := by
  set R : Record S m P := recOf hrec P hP with hRdef
  set R' : Record S m P' := recOf hrec P' hP' with hRdef'
  have e1 : tdep R = tdep (recOf hrec P hP) := rfl
  have e2 : tdep R' = tdep (recOf hrec P' hP') := rfl
  obtain ⟨L, hfirst, hPcand, hleast⟩ := hsel
  obtain ⟨hsel', hC1', hC2'⟩ := hInv.1 j hj P' hs'
  obtain ⟨L', hfirst', hPcand', hleast'⟩ := hsel'
  have ht : 1 ≤ tdep R := SKey.depth_pos (SPrep.rec_beyond R)
  have ht' : 1 ≤ tdep R' := SKey.depth_pos (SPrep.rec_beyond R')
  have htw' : tdep R' ≤ w := by
    rw [hw]
    exact depth_le_keyWidth hfin hrec hP'
  have hclass : InClass (ell2 S m) P (tdep R) L := by
    have h := hPcand.2
    rw [depth_of_hsucc hrec hP] at h
    exact h
  have hclass' : InClass (ell2 S m) P' (tdep R') L' := by
    have h := hPcand'.2
    rw [depth_of_hsucc hrec hP'] at h
    exact h
  have hPj : P ∈ LiveAt m hrec w j :=
    live_stage_mono hrec w (show j ≤ n by omega) hPcand.1

  rcases lt_trichotomy (y (ell2 S m) P 1) (y (ell2 S m) P' 1) with hlt | heq | hgt
  · right
    refine ⟨1, by
      refine ⟨le_rfl, ht, ht', ?_, ?_, hlt⟩
      · intro h; omega
      · intro s hs1 hslt; omega⟩
  · by_cases heps : R'.s = R.s
    · by_cases hdiff : ∃ s, 2 ≤ s ∧ s ≤ min (tdep R) (tdep R') ∧
          y (ell2 S m) P' s ≠ y (ell2 S m) P s
      · generalize hs1eq : Nat.find hdiff = s1
        have hs1spec : 2 ≤ s1 ∧ s1 ≤ min (tdep R) (tdep R') ∧
            y (ell2 S m) P' s1 ≠ y (ell2 S m) P s1 := by
          rw [← hs1eq]
          exact Nat.find_spec hdiff
        have hprev : ∀ s, 1 ≤ s → s < s1 →
            y (ell2 S m) P' s = y (ell2 S m) P s := by
          intro s hspos hslt
          by_cases hsone : s = 1
          · subst s; exact heq.symm
          · have hs2 : 2 ≤ s := by omega
            by_contra hne
            have hsu : s ≤ min (tdep R) (tdep R') := by omega
            have hmin : s1 ≤ s := by
              rw [← hs1eq]
              exact Nat.find_min' hdiff ⟨hs2, hsu, hne⟩
            omega
        rcases lt_trichotomy (y (ell2 S m) P s1)
            (y (ell2 S m) P' s1) with hlt | heq1 | hgt1
        · right
          refine ⟨s1, ?_⟩
          refine ⟨by omega,
            hs1spec.2.1.trans (min_le_left _ _),
            hs1spec.2.1.trans (min_le_right _ _),
            fun _ => heps, hprev, hlt⟩
        · exact (hs1spec.2.2 heq1.symm).elim
        · have hepsPP' : eps (ell2 S m) P = eps (ell2 S m) P' := by
            calc
              eps (ell2 S m) P = R.s := SPrep.rec_eps R
              _ = R'.s := heps.symm
              _ = eps (ell2 S m) P' := (SPrep.rec_eps R').symm
          have hb : KeyBefore (ell2 S m) w P L' :=
            SKey.keyBefore_of_profile (r := s1) htw' hclass'
              (by omega)
              (hs1spec.2.1.trans (min_le_right _ _))
              (fun s hs hslt => (hprev s hs hslt).symm)
              (fun _ => hepsPP') hgt1
          exact (SKey.not_live hfirst' hPj hb).elim
      · have hEqRange : ∀ s, 1 ≤ s → s ≤ min (tdep R) (tdep R') →
            y (ell2 S m) P' s = y (ell2 S m) P s := by
          intro s hspos hsu
          by_cases hsone : s = 1
          · subst s; exact heq.symm
          · have hs2 : 2 ≤ s := by omega
            by_contra hne
            exact hdiff ⟨s, hs2, hsu, hne⟩
        by_cases hle : tdep R' ≤ tdep R
        · have hLclass : InClass (ell2 S m) P' (tdep R') L := by
            refine ⟨?_, ?_⟩
            · calc
                eps (ell2 S m) L = eps (ell2 S m) P := hclass.1
                _ = R.s := SPrep.rec_eps R
                _ = R'.s := heps.symm
                _ = eps (ell2 S m) P' := (SPrep.rec_eps R').symm
            · intro s hspos hst
              calc
                y (ell2 S m) L s = y (ell2 S m) P s :=
                  hclass.2 s hspos (hst.trans hle)
                _ = y (ell2 S m) P' s :=
                  (hEqRange s hspos (le_min (hst.trans hle) hst)).symm
          have hC2 := hC2'
          unfold ClaimTwo at hC2
          have hnot := hC2 n (by omega) L hfirst.1
          rw [depth_of_hsucc hrec hP'] at hnot
          exact (hnot hLclass).elim
        · have hltDepth : tdep R < tdep R' := by omega
          have hLPclass : InClass (ell2 S m) P (tdep R) L' := by
            refine ⟨?_, ?_⟩
            · calc
                eps (ell2 S m) L' = eps (ell2 S m) P' := hclass'.1
                _ = R'.s := SPrep.rec_eps R'
                _ = R.s := heps
                _ = eps (ell2 S m) P := (SPrep.rec_eps R).symm
            · intro s hspos hst
              calc
                y (ell2 S m) L' s = y (ell2 S m) P' s :=
                  hclass'.2 s hspos (by omega)
                _ = y (ell2 S m) P s :=
                  hEqRange s hspos (le_min hst (by omega))
          have hCand : P ∈ MinDepth.Cand S m (ell2 S m) (recData hrec)
              (Stage m hrec w j) L' := by
            refine ⟨hPj, ?_⟩
            rw [depth_of_hsucc hrec hP]
            exact hLPclass
          have hd := hleast' P hCand
          rw [depth_of_hsucc hrec hP', depth_of_hsucc hrec hP] at hd
          omega
    · have hcases :
          (R'.s = .plus ∧ R.s = .minus) ∨ (R'.s = .minus ∧ R.s = .plus) := by
        cases hR' : R'.s <;> cases hR : R.s <;> simp_all
      rcases hcases with ⟨hp, hm⟩ | ⟨hm, hp⟩
      · exact Or.inl ⟨heq.symm, hp, hm⟩
      · have hcur : eps (ell2 S m) P = .plus := by
          calc
            eps (ell2 S m) P = R.s := SPrep.rec_eps R
            _ = .plus := hp
        have hprev : eps (ell2 S m) P' = .minus := by
          calc
            eps (ell2 S m) P' = R'.s := SPrep.rec_eps R'
            _ = .minus := hm
        have hb : KeyBefore (ell2 S m) w P L' :=
          keyBefore_of_orientation ht' hclass' heq hcur hprev
        exact (SKey.not_live hfirst' hPj hb).elim
  · have hb : KeyBefore (ell2 S m) w P L' :=
      SKey.keyBefore_of_profile (r := 1) htw' hclass' le_rfl ht'
        (fun s hs hslt => by omega) (fun hs => by omega) hgt
    exact (SKey.not_live hfirst' hPj hb).elim

/-- A stopped current replay has an earlier selected replay at its stop cell. -/
private theorem stop_source {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) (hInv : RunInv hrec w n) {P : Path Label}
    (hP : HSuccessful S m P)
    (hstop : (replayed (Stage m hrec w n) (Epre (recOf hrec P hP))).length <
      (Epre (recOf hrec P hP)).length) :
    ∃ (j : ℕ) (hj : j < n) (P' : Path Label)
      (hs' : SelectedAt m hrec w j P') (hP' : HSuccessful S m P'),
      SEarlier S m (Stage m hrec w n) (Epre (recOf hrec P hP))
        (recOf hrec P' hP')
        (replayed (Stage m hrec w j) (Epre (recOf hrec P' hP'))) := by
  set R : Record S m P := recOf hrec P hP with hRdef
  obtain ⟨t, ht, hne⟩ := replayed_stop (Stage m hrec w n) (Epre R) hstop
  have hget :
      ((Epre R)[(replayed (Stage m hrec w n) (Epre R)).length]).1 =
        ps (Epre R) (replayed (Stage m hrec w n) (Epre R)).length := by
    rw [← GrowsProduced.tl_eq_getElem (Epre R) hstop]
    rfl
  rw [hget] at ht
  have hvac0 := (SPrep.rec_grows R).2.2.1
    (tl (Epre R) (replayed (Stage m hrec w n) (Epre R)).length)
    (SP.tl_mem hstop)
  have hvac : S.seed (ps (Epre R) (replayed (Stage m hrec w n) (Epre R)).length) = none := by
    simpa [ps] using hvac0
  rcases hInv.2 _ _ ht with hseed | ⟨j, hj, P', hs', hmem⟩
  · rw [hseed] at hvac
    cases hvac
  · obtain ⟨hsel', hC1', hC2'⟩ := hInv.1 j hj P' hs'
    obtain ⟨L', hfirst', hPcand', hleast'⟩ := hsel'
    have hP' : HSuccessful S m P' := hPcand'.1.1
    set R' : Record S m P' := recOf hrec P' hP' with hRdef'
    have hmem' :
        (ps (Epre R) (replayed (Stage m hrec w n) (Epre R)).length, t) ∈
          replayed (Stage m hrec w j) (Epre R') := by
      rw [← recPrefix_of_hsucc hrec hP']
      exact hmem
    refine ⟨j, hj, P', hs', hP', ?_⟩
    refine
      { pre := replayed_prefix _ _
        inα := ?_
        len := ?_
        cell := ?_ }
    · intro a ha
      have ha' : a ∈ replayed (Stage m hrec w j)
          (MinDepth.recPrefix (recData hrec) P') := by
        rw [recPrefix_of_hsucc hrec hP']
        exact ha
      exact selected_replayed_held hrec w hs' hP' (by omega) a ha'
    · have hlen := hC1'.2
      rw [recData_of_hsucc hrec hP', recPrefix_of_hsucc hrec hP'] at hlen
      exact hlen
    · obtain ⟨i, hi, htli⟩ := exists_tl_eq_of_mem hmem'
      refine ⟨i, hi, ?_⟩
      have h := congrArg Prod.fst htli
      exact h

private theorem stop_contradiction {S : System 2 Label} {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (hS : StmtS S m) (w : ℕ) (hw : w = keyWidth hfin hrec)
    {n : ℕ} (hInv : RunInv hrec w n) {P : Path Label}
    (hs : SelectedAt m hrec w n P) (hP : HSuccessful S m P)
    (hsel : SelectionData hrec w n P) {Y : Path Label}
    (hYlive : Y ∈ LiveAt m hrec w n)
    (hpre : ∀ i, i ≤ (recOf hrec P hP).k → tl Y i = tl P i)
    (hsucc : ps Y ((recOf hrec P hP).k + 1) = ps (recOf hrec P hP).D 0)
    (hvis : Visible Y (recOf hrec P hP).k)
    (hyclass : InClass (ell2 S m) P (tdep (recOf hrec P hP)) Y)
    (hcomp : ¬ ConflictsWith Y
      (replayAsm (Stage m hrec w n) (Epre (recOf hrec P hP))))
    (hconf : ConflictsWith Y (TypedWord.asm (Epre (recOf hrec P hP)))) : False := by
  set R : Record S m P := recOf hrec P hP with hRdef
  have hstop := replay_stops_of_conflict (SPrep.rec_path R) hconf hcomp
  obtain ⟨j, hj, P', hs', hP', hearlier⟩ :=
    stop_source hrec w n hInv hP hstop
  set R' : Record S m P' := recOf hrec P' hP' with hRdef'
  obtain ⟨L, hfirst, hPcand, hleast⟩ := id hsel
  have hLP : InClass (ell2 S m) P (tdep R) L := by
    have h := hPcand.2
    rw [depth_of_hsucc hrec hP] at h
    exact h
  have htw : tdep R ≤ w := record_depth_le_width hfin hrec w hw hP
  have hcommon : SCommon S m (Stage m hrec w n) w WellOrderingRel L P R Y :=
    { below := hbelow
      first := hfirst
      tw := htw
      inclass := hLP
      live := hYlive
      pre := hpre
      succ := hsucc
      vis := hvis
      yclass := hyclass
      stop := hstop
      comp := hcomp }
  have hentry := prior_entry hfin hrec w hw hInv hj hs hP hsel hs' hP'
  exact hS R R' hcommon hearlier hentry

private theorem claims_of_selected {S : System 2 Label} {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (hT : StmtT S m) (hN : StmtN S m) (hS : StmtS S m)
    (w : ℕ) (hw : w = keyWidth hfin hrec) {n : ℕ}
    (hInv : RunInv hrec w n) {P : Path Label}
    (hs : SelectedAt m hrec w n P) (hsel : SelectionData hrec w n P) :
    ClaimOne hrec w n P ∧ ClaimTwo hrec w n P := by
  obtain ⟨L, hfirst, hPcand, hleast⟩ := id hsel
  have hP : HSuccessful S m P := hPcand.1.1
  set R : Record S m P := recOf hrec P hP with hRdef
  have hstage0 := stage_succ_of_selected hrec w n hs
  have hstage : Stage m hrec w (n + 1) = replayAsm (Stage m hrec w n) (Epre R) := by
    rw [hstage0]
    exact congrArg _ (recPrefix_of_hsucc hrec hP)
  have hLP : InClass (ell2 S m) P (tdep R) L := by
    have h := hPcand.2
    rw [depth_of_hsucc hrec hP] at h
    exact h
  have htw : tdep R ≤ w := record_depth_le_width hfin hrec w hw hP

  have hconfStage : ConflictsWith P (Stage m hrec w (n + 1)) := by
    by_contra hcompStage
    have hcompReplay : ¬ ConflictsWith P
        (replayAsm (Stage m hrec w n) (Epre R)) := by
      intro hc
      apply hcompStage
      rw [hstage]
      exact hc
    have hconfE : ConflictsWith P (TypedWord.asm (Epre R)) :=
      hT hbelow R hP (fun i hi => rfl) (SPrep.rec_D0 R).symm
        (SPrep.rec_visP R) rfl
    exact stop_contradiction hbelow hfin hrec hS w hw hInv hs hP hsel
      hPcand.1 (fun i hi => rfl) (SPrep.rec_D0 R).symm
      (SPrep.rec_visP R) (inClass_refl (ell2 S m) P (tdep R))
      hcompReplay hconfE

  have hconfReplay : ConflictsWith P
      (replayAsm (Stage m hrec w n) (Epre R)) := by
    have h := hconfStage
    rw [hstage] at h
    exact h
  have hlen : R.k + 2 ≤
      (replayed (Stage m hrec w n) (Epre R)).length :=
    replay_length_of_conflict R hP hPcand.1.2 hconfReplay

  have hC1 : ClaimOne hrec w n P := by
    refine ⟨hconfStage, ?_⟩
    rw [recData_of_hsucc hrec hP, recPrefix_of_hsucc hrec hP]
    exact hlen

  have hC2 : ClaimTwo hrec w n P := by
    unfold ClaimTwo
    intro r hnr X hXlive hXP0
    have hXnext : X ∈ LiveAt m hrec w (n + 1) :=
      live_stage_mono hrec w hnr hXlive
    have hXreplay : X ∈ MinDepth.Live S m
        (replayAsm (Stage m hrec w n) (Epre R)) := by
      rw [← hstage]
      exact hXnext
    have hXP : InClass (ell2 S m) P (tdep R) X := by
      rw [depth_of_hsucc hrec hP] at hXP0
      exact hXP0
    obtain ⟨q, hq, hq0, hq1, hdisj, hYreplay,
      hYpre, hYsucc, hYvis, hYclass⟩ :=
      hN hbelow R hfirst hPcand.1 htw hLP hlen hXreplay hXP
    have hYnext : Xnorm R X q ∈ LiveAt m hrec w (n + 1) := by
      show Xnorm R X q ∈ MinDepth.Live S m (Stage m hrec w (n + 1))
      rw [hstage]
      exact hYreplay
    have hYlive : Xnorm R X q ∈ LiveAt m hrec w n :=
      live_stage_mono hrec w (Nat.le_succ n) hYnext
    have ht : 1 ≤ tdep R := SKey.depth_pos (SPrep.rec_beyond R)
    have hy1 : y (ell2 S m) (Xnorm R X q) 1 = y (ell2 S m) P 1 :=
      hYclass.2 1 le_rfl ht
    have hconfE : ConflictsWith (Xnorm R X q) (TypedWord.asm (Epre R)) :=
      hT hbelow R hYreplay.1 hYpre hYsucc hYvis hy1
    exact stop_contradiction hbelow hfin hrec hS w hw hInv hs hP hsel
      hYlive hYpre hYsucc hYvis hYclass hYreplay.2 hconfE

  exact ⟨hC1, hC2⟩

private theorem provenance_succ_selected {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) (hprov : Provenance hrec w n) {P : Path Label}
    (hs : SelectedAt m hrec w n P) (hP : HSuccessful S m P) :
    Provenance hrec w (n + 1) := by
  intro p t hpt
  rw [stage_succ_of_selected hrec w n hs] at hpt
  unfold replayAsm at hpt
  cases hα : Stage m hrec w n p with
  | none =>
      simp only [hα] at hpt
      have hEpath : IsPath S (MinDepth.recPrefix (recData hrec) P) := by
        rw [recPrefix_of_hsucc hrec hP]
        exact SPrep.rec_path (recOf hrec P hP)
      have hFpath : IsPath S
          (replayed (Stage m hrec w n) (MinDepth.recPrefix (recData hrec) P)) :=
        replayed_isPath hEpath
      have hmem : (p, t) ∈ replayed (Stage m hrec w n)
          (MinDepth.recPrefix (recData hrec) P) :=
        asm_eq_some_mem (GrowsProduced.nodup_positions hFpath) hpt
      exact Or.inr ⟨n, Nat.lt_succ_self n, P, hs, hmem⟩
  | some x =>
      simp only [hα] at hpt
      have hxt : x = t := by simpa using hpt
      subst t
      rcases hprov p x hα with h | ⟨j, hj, Q, hQ, hm⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, Q, hQ, hm⟩

private theorem provenance_succ_none {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) (hprov : Provenance hrec w n)
    (hpick : PickAt m hrec w n = none) : Provenance hrec w (n + 1) := by
  intro p t hpt
  rw [stage_succ_of_none hrec w n hpick] at hpt
  rcases hprov p t hpt with h | ⟨j, hj, Q, hQ, hm⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, by omega, Q, hQ, hm⟩

/-! ## 7. Finite descent once the invariant is available -/

private theorem eventually_empty_of_strict_descent {α : Type*} (A : ℕ → Set α)
    (hfinite : (A 0).Finite)
    (hmono : ∀ n, A (n + 1) ⊆ A n)
    (hstrict : ∀ n, (A n).Nonempty → A (n + 1) ⊂ A n) :
    ∃ n, A n = ∅ := by
  classical
  by_contra hno
  have hne : ∀ n, (A n).Nonempty := by
    intro n
    rw [Set.nonempty_iff_ne_empty]
    intro e
    exact hno ⟨n, e⟩
  have hmono_le : ∀ {a b}, a ≤ b → A b ⊆ A a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ b _ ih => exact fun x hx => ih (hmono b hx)
  have hfinite_all : ∀ n, (A n).Finite := fun n => hfinite.subset (hmono_le (Nat.zero_le n))
  have hdec : ∀ n, (A (n + 1)).ncard < (A n).ncard := fun n =>
    Set.ncard_lt_ncard (hstrict n (hne n)) (hfinite_all n)
  have hbound : ∀ n, (A n).ncard + n ≤ (A 0).ncard := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hd := hdec n
        omega
  have := hbound ((A 0).ncard + 1)
  omega

/-! ## 8. Combination theorem -/

/-- THE CORE: the paper's simultaneous strong induction (Claims 1 and 2, provenance). -/
theorem run_inv (S : System 2 Label) (htemp : S.TemperatureOne) (m : ℕ+)
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (hRep : StmtReplay S m) (hT : StmtT S m) (hN : StmtN S m) (hS : StmtS S m)
    (w : ℕ) (hw : w = keyWidth hfin hrec) :
    ∀ n, RunInv hrec w n := by
  intro n
  induction n with
  | zero =>
      refine ⟨?_, ?_⟩
      · intro j hj P hs
        omega
      · intro p t hpt
        left
        simpa [Stage, MinDepth.stage] using hpt
  | succ n ih =>
      cases hpick : PickAt m hrec w n with
      | none =>
          refine ⟨?_, provenance_succ_none hrec w n ih.2 hpick⟩
          intro j hj P hs
          by_cases hjn : j < n
          · exact ih.1 j hjn P hs
          · have hjeq : j = n := by omega
            subst j
            unfold SelectedAt at hs
            rw [hpick] at hs
            cases hs
      | some P0 =>
          have hs0 : SelectedAt m hrec w n P0 := hpick
          have hsel0 : SelectionData hrec w n P0 :=
            pick_spec_of_eq_some (x2 := ell2 S m) (w := w)
              (rec := recData hrec) hpick
          obtain ⟨L0, hfirst0, hPcand0, hleast0⟩ := id hsel0
          have hP0 : HSuccessful S m P0 := hPcand0.1.1
          obtain ⟨hC10, hC20⟩ :=
            claims_of_selected hbelow hfin hrec hT hN hS w hw ih hs0 hsel0
          refine ⟨?_, provenance_succ_selected hrec w n ih.2 hs0 hP0⟩
          intro j hj P hs
          by_cases hjn : j < n
          · exact ih.1 j hjn P hs
          · have hjeq : j = n := by omega
            subst j
            unfold SelectedAt at hs
            have hPP0 : P = P0 := Option.some.inj (hs.symm.trans hpick)
            subst P
            exact ⟨hsel0, hC10, hC20⟩

theorem combination_of_lemmas (S : System 2 Label) (htemp : S.TemperatureOne) (m : ℕ+)
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (hRep : StmtReplay S m) (hT : StmtT S m) (hN : StmtN S m) (hS : StmtS S m) :
    ∃ α : S.State, S.Producible α ∧ (∀ p ∈ α.1.support, p 1 < hHeight m) ∧
      ∀ P, HSuccessful S m P → ConflictsWith P α.1 := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, w = keyWidth hfin hrec := ⟨_, rfl⟩

  /-
  This is the one unfinished `have`.  Its statement is exactly the simultaneous strong
  induction requested in the question.  The induction step must use `hT`, `hN`, and `hS` as
  described after the file; no additional mathematical hypothesis is needed.
  -/
  have hInv : ∀ n, RunInv hrec w n :=
    run_inv S htemp m hbelow hfin hrec hRep hT hN hS w hw

  have hlive_mono : ∀ n, LiveAt m hrec w (n + 1) ⊆ LiveAt m hrec w n := by
    intro n
    exact live_stage_mono hrec w (Nat.le_succ n)

  have hlive_strict : ∀ n, (LiveAt m hrec w n).Nonempty →
      LiveAt m hrec w (n + 1) ⊂ LiveAt m hrec w n := by
    intro n hne
    obtain ⟨P, L, hpick, hfirst, hPcand, hleast⟩ :=
      pick_exists_of_live (x2 := ell2 S m) (w := w)
        (rec := recData hrec) hfin hne
    have hs : SelectedAt m hrec w n P := hpick
    obtain ⟨hsel, hC1, hC2⟩ := (hInv (n + 1)).1 n (by omega) P hs
    refine ⟨hlive_mono n, ?_⟩
    intro heq
    have hPnext : P ∈ LiveAt m hrec w (n + 1) := by
      exact heq hPcand.1
    exact hPnext.2 hC1.1

  have hLive0 : (LiveAt m hrec w 0).Finite := live_finite hfin _
  obtain ⟨N, hNempty⟩ := eventually_empty_of_strict_descent
    (fun n => LiveAt m hrec w n) hLive0 hlive_mono hlive_strict

  obtain ⟨β, hβprod, hβraw, hβlow⟩ :=
    stage_state htemp hbelow hfin hrec hRep w N
  refine ⟨β, hβprod, hβlow, ?_⟩
  intro P hP
  by_contra hcomp
  have hLive : P ∈ LiveAt m hrec w N := ⟨hP, by rw [← hβraw]; exact hcomp⟩
  rw [hNempty] at hLive
  exact hLive

end

end MW17.Comb
end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.SStmt
import Lemmas.SKey
import Lemmas.SPrep
import Lemmas.SP
import Lemmas.DSplice
import Lemmas.DLastContact
import Lemmas.ClaimU
-/
/- Source Lemmas.LemmaN; source SHA256 22d4d0943032cef3012e1d4e373f266397620f22180ab6b57045fd1a90b75755 -/
section
set_option autoImplicit false


/-!
# Lemma N: normalization at the replayed cutoff

UNCOMPILED.
Intended environment: Lean 4.30.0,
Mathlib c5ea00351c28e24afc9f0f84379aa41082b1188f.
-/

namespace MW17.LemmaTN

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry MW17 MW17.Profile MW17.LemmaS

variable {Label : Type*} [DecidableEq Label]

/-- `X° = P[0..k] D_0 X[q+2..]` of Lemma N. -/
def Xnorm {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} (R : Record S m P)
    (X : List (PTile Label)) (q : ℕ) : List (PTile Label) :=
  P.take (R.k + 1) ++ R.D.take 1 ++ X.drop (q + 2)

/-! ## List access and compatibility -/

private theorem n_tl_take {W : List (PTile Label)} {n i : ℕ} (hi : i < n) :
    tl (W.take n) i = tl W i := by
  unfold tl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt hi]

private theorem n_take_index {W : List (PTile Label)} {n : ℕ} {a : PTile Label}
    (ha : a ∈ W.take n) :
    ∃ i, i < n ∧ i < W.length ∧ tl W i = a := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ha
  have hil : i < min n W.length := by
    simpa only [List.length_take] using hi
  have hin : i < n := by omega
  have hiW : i < W.length := by omega
  refine ⟨i, hin, hiW, ?_⟩
  calc
    tl W i = tl (W.take n) i := (n_tl_take hin).symm
    _ = (W.take n)[i] := by
      unfold tl
      rw [List.getD_eq_getElem _ _ hi]
    _ = a := he

private theorem n_replayed_length_le
    (α : RawAssembly 2 (GluePort Label)) (E : List (PTile Label)) :
    (replayed α E).length ≤ E.length := by
  obtain ⟨T, hT⟩ := replayed_prefix α E
  have h := congrArg List.length hT
  simp only [List.length_append] at h
  omega

private theorem n_live_before_replay
    {S : System 2 Label} {m : ℕ+} {α : RawAssembly 2 (GluePort Label)}
    {E X : List (PTile Label)}
    (hX : X ∈ MinDepth.Live S m (replayAsm α E)) :
    X ∈ MinDepth.Live S m α := by
  refine ⟨hX.1, ?_⟩
  rintro ⟨a, ha, t, hat, hne⟩
  exact hX.2 ⟨a, ha, t, replayAsm_extends α E a.1 t hat, hne⟩

/-- Only the retained first-source prefix, not the whole source, needs
    to have been replayed. -/
private theorem n_splice_live_replay
    {S : System 2 Label} {m : ℕ+} {α : RawAssembly 2 (GluePort Label)}
    {E X : List (PTile Label)} {v b : ℕ}
    (hE : GrowsFrom S S.seedState E) (hElow : NowhereHSuccessful m E)
    (hX : X ∈ MinDepth.Live S m (replayAsm α E))
    (hv : v < (replayed α E).length) (hb : b < X.length)
    (hpos : ps X b = ps E v)
    (hdisj : ∀ y a, b < y → y < X.length → a ≤ v → ps X y ≠ ps E a) :
    DSplice.splice E X v b ∈ MinDepth.Live S m (replayAsm α E) := by
  have hvE : v < E.length := lt_of_lt_of_le hv (n_replayed_length_le α E)
  have heq : tl X b = tl E v :=
    SKey.tile_eq_replay hE.1 hX.2 hv hb hpos
  refine ⟨SP.sp_mem_PU hE hElow hX.1 hvE hb heq hdisj, ?_⟩
  rintro ⟨a, ha, t, hat, hne⟩
  change a ∈ E.take (v + 1) ++ X.drop (b + 1) at ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨i, hiv, _, hai⟩ := n_take_index ha
    have hh := SKey.replayAsm_of_lt (α := α) hE.1 (r := i) (by omega)
    change replayAsm α E (tl E i).1 = some (tl E i).2 at hh
    rw [hai] at hh
    rw [hh] at hat
    exact hne (Option.some.inj hat).symm
  · exact hX.2 ⟨a, List.mem_of_mem_drop ha, t, hat, hne⟩

/-! ## Lowest glues, directions, and splice edges -/

private theorem n_visible_of_lowest
    {S : System 2 Label} {W : List (PTile Label)} {C : ℤ} {p : ℕ}
    (hW : IsPath S W) (hodd : C % 2 = 1) (hp : VisibleGlueOn W C p) :
    Visible W p := by
  have hhor := SPrep.horiz_of_odd hW (j := p) hp.1 (by rw [hp.2.1]; exact hodd)
  refine ⟨hp.1, hhor.1, ?_⟩
  intro j hj hne hm
  have hlt := SPrep.lowest_lt hW hp hj (hm.1.trans hp.2.1) hne
  exact (not_le_of_gt hlt) hm.2

private theorem n_lowest_from_height
    {W : List (PTile Label)} {C c : ℤ}
    (hy : yOn W C = ((c : ℤ) : WithTop ℤ)) :
    ∃ p, VisibleGlueOn W C p ∧ mid2 W p 1 = c := by
  have hne : yOn W C ≠ ⊤ := by
    rw [hy]
    exact WithTop.coe_ne_top
  obtain ⟨p, hp⟩ := yOn_ne_top_iff.mp hne
  have he : ((mid2 W p 1 : ℤ) : WithTop ℤ) = ((c : ℤ) : WithTop ℤ) :=
    (yOn_eq hp).symm.trans hy
  refine ⟨p, hp, ?_⟩
  exact le_antisymm
    (WithTop.coe_le_coe.mp (le_of_eq he))
    (WithTop.coe_le_coe.mp (le_of_eq he.symm))

private theorem n_lowest_output
    {S : System 2 Label} {W : List (PTile Label)} {C : ℤ} {p : ℕ}
    (hW : IsPath S W) (hodd : C % 2 = 1) (hp : VisibleGlueOn W C p) :
    OutputDir W p (eps C W).dir := by
  have hh := SPrep.horiz_of_odd hW (j := p) hp.1 (by rw [hp.2.1]; exact hodd)
  rcases hh.2 with he | hw
  · have hd : OutputDir W p Side.plus.dir :=
      SPrep.outputDir_of_coords (s := .plus) hp.1
        (by simpa only [Profile.sign] using he) hh.1
    have heps := SPrep.eps_eq_of hW hp hd
    rw [heps]
    exact hd
  · have hd : OutputDir W p Side.minus.dir :=
      SPrep.outputDir_of_coords (s := .minus) hp.1
        (by simp only [Profile.sign]; omega) hh.1
    have heps := SPrep.eps_eq_of hW hp hd
    rw [heps]
    exact hd

private theorem n_output_transfer
    {F W : List (PTile Label)} {u i : ℕ} {e : Side}
    (hi : i + 1 < W.length)
    (h0 : ps W i = ps F u) (h1 : ps W (i + 1) = ps F (u + 1))
    (hd : OutputDir F u e.dir) : OutputDir W i e.dir := by
  refine ⟨hi, ?_⟩
  change ps W (i + 1) = Position.translate e.dir.step (ps W i)
  rw [h0, h1]
  exact hd.2

/-- KEY is used only to transport the direction of a lowest glue to an
    outward line. The sign is not implemented by reflecting the system. -/
private theorem n_key_direction
    {S : System 2 Label} {W : List (PTile Label)} {x2 C : ℤ}
    {v q : ℕ} {e : Side}
    (hW : IsPath S W)
    (htop : ∀ i, i + 1 < W.length → ps W i 1 < ps W (W.length - 1) 1)
    (hx2 : x2 % 2 = 1) (hC : C % 2 = 1)
    (hv : VisibleGlueOn W x2 v) (hdv : OutputDir W v e.dir)
    (hq : VisibleGlueOn W C q) (hb : 0 < sign e * (C - x2)) :
    v < q ∧ OutputDir W q e.dir := by
  have hvc := SPrep.outputDir_coords hdv
  have hqv := n_visible_of_lowest hW hC hq
  have hb' : 0 < (ps W (v + 1) 0 - ps W v 0) * (mid2 W q 0 - x2) := by
    rw [hq.2.1, hvc.1, add_sub_cancel_left]
    exact hb
  obtain ⟨hvq, hdir⟩ := ClaimU.key_order hW htop hx2 hv hqv hb'
  refine ⟨hvq, SPrep.outputDir_of_coords (s := e) hq.1 ?_ hqv.2.1⟩
  omega

/-- Every splice edge is either a retained prefix edge or a source-suffix
    edge, including the joining edge. -/
private theorem n_splice_edge_property
    {E X : List (PTile Label)} {v b : ℕ} {C : ℤ} {pred : ℤ → Prop}
    (hv : v < E.length) (hb : b < X.length) (hpos : ps E v = ps X b)
    (hE : ∀ j, j < v → mid2 E j 0 = C → pred (mid2 E j 1))
    (hX : ∀ j, b ≤ j → j + 1 < X.length → mid2 X j 0 = C → pred (mid2 X j 1)) :
    ∀ j, j + 1 < (DSplice.splice E X v b).length →
      mid2 (DSplice.splice E X v b) j 0 = C →
        pred (mid2 (DSplice.splice E X v b) j 1) := by
  intro j hj hc
  have hlen := DSplice.length_splice E X v b hv
  by_cases hjv : j < v
  · have hm := DSplice.mid2_splice_lt E X v b j hv hjv
    rw [hm] at hc ⊢
    exact hE j hjv hc
  · have hvj : v ≤ j := by omega
    have hm := DSplice.mid2_splice_ge E X v b j hv hpos hvj
    rw [hm] at hc ⊢
    exact hX (b + (j - v)) (by omega) (by rw [hlen] at hj; omega) hc

/-- If a splice keeps the finite base-line minimum shared by its two
    source paths, it also keeps their common orientation. This is the
    orientation-coordinate check, independent of any common path index. -/
private theorem n_eps_splice_equal
    {S : System 2 Label} {F X : List (PTile Label)} {v b : ℕ} {C : ℤ}
    (hF : IsPath S F) (hX : IsPath S X)
    (hQ : IsPath S (DSplice.splice F X v b))
    (hv : v < F.length) (hb : b < X.length) (hpos : ps F v = ps X b)
    (hodd : C % 2 = 1) (hne : yOn F C ≠ ⊤)
    (hYX : yOn X C = yOn F C) (heps : eps C X = eps C F)
    (hy : yOn (DSplice.splice F X v b) C = yOn F C) :
    eps C (DSplice.splice F X v b) = eps C F := by
  have hneQ : yOn (DSplice.splice F X v b) C ≠ ⊤ := by
    intro h
    exact hne (hy.symm.trans h)
  obtain ⟨j, hj⟩ := yOn_ne_top_iff.mp hneQ
  have hbase : yOn F C =
      ((mid2 (DSplice.splice F X v b) j 1 : ℤ) : WithTop ℤ) :=
    hy.symm.trans (yOn_eq hj)
  have hlen := DSplice.length_splice F X v b hv
  by_cases hjv : j < v
  · have hm := DSplice.mid2_splice_lt F X v b j hv hjv
    have hjF : j + 1 < F.length := by omega
    have hcF : mid2 F j 0 = C := by simpa only [hm] using hj.2.1
    have hyF : yOn F C = ((mid2 F j 1 : ℤ) : WithTop ℤ) := by
      simpa only [hm] using hbase
    have hgF := SKey.glueOn_of_yOn hjF hcF hyF
    have hdF := n_lowest_output hF hodd hgF
    have h0 : ps (DSplice.splice F X v b) j = ps F j :=
      DLastContact.ps_splice_le F X v b j hv (by omega)
    have h1 : ps (DSplice.splice F X v b) (j + 1) = ps F (j + 1) :=
      DLastContact.ps_splice_le F X v b (j + 1) hv (by omega)
    exact SPrep.eps_eq_of hQ hj (n_output_transfer hj.1 h0 h1 hdF)
  · have hvj : v ≤ j := by omega
    have hm := DSplice.mid2_splice_ge F X v b j hv hpos hvj
    have hjX : b + (j - v) + 1 < X.length := by
      have hj' := hj.1
      change j + 1 < (DSplice.splice F X v b).length at hj'
      rw [hlen] at hj'
      omega
    have hcX : mid2 X (b + (j - v)) 0 = C := by
      simpa only [hm] using hj.2.1
    have hyX : yOn X C = ((mid2 X (b + (j - v)) 1 : ℤ) : WithTop ℤ) := by
      exact hYX.trans (by simpa only [hm] using hbase)
    have hgX := SKey.glueOn_of_yOn hjX hcX hyX
    have hdX := n_lowest_output hX hodd hgX
    have h0 : ps (DSplice.splice F X v b) j = ps X (b + (j - v)) :=
      DSplice.ps_splice_ge F X v b j hv hpos hvj
    have h1 : ps (DSplice.splice F X v b) (j + 1) =
        ps X (b + (j - v) + 1) := by
      have hh := DSplice.ps_splice_ge F X v b (j + 1) hv hpos (by omega)
      simpa only [show b + (j + 1 - v) = b + (j - v) + 1 by omega] using hh
    exact (SPrep.eps_eq_of hQ hj (n_output_transfer hj.1 h0 h1 hdX)).trans heps

/-! ## Record-prefix bookkeeping -/

private theorem n_E_ps
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) (hD2 : 2 ≤ R.D.length) {i : ℕ} (hi : i ≤ R.k + 1) :
    ps (Epre R) i = ps P i := by
  by_cases hik : i ≤ R.k
  · exact SPrep.rec_ps_le R hik
  · have he : i = R.k + 1 := by omega
    subst i
    exact SPrep.rec_ps_succ R hD2

private theorem n_E_mid
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) (hD2 : 2 ≤ R.D.length) {i : ℕ} (hi : i ≤ R.k) :
    mid2 (Epre R) i = mid2 P i := by
  unfold mid2
  rw [n_E_ps R hD2 (by omega), n_E_ps R hD2 (by omega)]

private theorem n_E_tl_succ
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) (hD2 : 2 ≤ R.D.length) :
    tl (Epre R) (R.k + 1) = tl R.D 0 := by
  change tl (P.take (R.k + 1) ++ R.D.dropLast) (R.k + 1) = tl R.D 0
  rw [ClaimU.tl_take_append_gt P R.D.dropLast
    (k := R.k) (j := R.k + 1) (by have := SPrep.rec_kP R; omega) (by omega)]
  simp only [Nat.sub_self]
  exact ClaimU.tl_dropLast_zero hD2

private theorem n_take_dropLast_one {D : List (PTile Label)} (hD2 : 2 ≤ D.length) :
    D.dropLast.take 1 = D.take 1 := by
  cases D with
  | nil => simp at hD2
  | cons a D =>
    cases D with
    | nil => simp at hD2
    | cons b T => simp

private theorem n_E_take
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) (hD2 : 2 ≤ R.D.length) :
    (Epre R).take (R.k + 2) = P.take (R.k + 1) ++ R.D.take 1 := by
  have hl : (P.take (R.k + 1)).length = R.k + 1 := by
    have hk := SPrep.rec_kP R
    simp only [List.length_take]
    omega
  change (P.take (R.k + 1) ++ R.D.dropLast).take (R.k + 2) = _
  rw [List.take_append, List.take_take,
    Nat.min_eq_right (show R.k + 1 ≤ R.k + 2 by omega), hl,
    show R.k + 2 - (R.k + 1) = 1 by omega,
    n_take_dropLast_one hD2]

private theorem n_norm_splice
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) (hD2 : 2 ≤ R.D.length) (X : List (PTile Label)) (q : ℕ) :
    Xnorm R X q = DSplice.splice (Epre R) X (R.k + 1) (q + 1) := by
  change P.take (R.k + 1) ++ R.D.take 1 ++ X.drop (q + 2) =
    (Epre R).take (R.k + 2) ++ X.drop (q + 2)
  rw [n_E_take R hD2]

private theorem n_E_eps
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) : eps (ell2 S m) (Epre R) = R.s := by
  obtain ⟨p, hp, hd, hpE⟩ := SPrep.rec_p1 R
  have hpk : p + 1 ≤ R.k := by
    obtain ⟨r, hr, hrk⟩ := R.encl.2.1
    have he : r = p := SPrep.lowest_unique (SPrep.rec_hsucc R).1.1 hr hp
    simpa only [he] using hrk
  have hdE : OutputDir (Epre R) p R.s.dir :=
    n_output_transfer hpE.1
      (SPrep.rec_ps_le R (by omega)) (SPrep.rec_ps_le R hpk) hd
  exact SPrep.eps_eq_of (SPrep.rec_path R) hpE hdE

private theorem n_depth_line
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) :
    1 ≤ tdep R ∧ lam2 (ell2 S m) R.s (tdep R) = mid2 P R.k 0 := by
  have ht : 1 ≤ tdep R := SKey.depth_pos (SPrep.rec_beyond R)
  have hr := SPrep.lam_range (SPrep.ell2_odd S m) (SPrep.rec_k_odd R)
    (SPrep.rec_beyond R) (s := tdep R) ht (show tdep R ≤ tdep R from le_rfl)
  exact ⟨ht, hr.2.2.2.2 rfl⟩

/-- Compare on fixed record-side lines first. The base-height equality
    is precisely where the orientation of the candidate must be proved. -/
private theorem n_before_of_fixed_lines
    {S : System 2 Label} {m : ℕ+} {P L Q : List (PTile Label)} {w : ℕ}
    (R : Record S m P) (htw : tdep R ≤ w)
    (hLP : InClass (ell2 S m) P (tdep R) L)
    (hweak : ∀ s, 1 ≤ s → s ≤ tdep R →
      y (ell2 S m) P s ≤ yOn Q (lam2 (ell2 S m) R.s s))
    (hstrict : y (ell2 S m) P (tdep R) <
      yOn Q (lam2 (ell2 S m) R.s (tdep R)))
    (heps : yOn Q (ell2 S m) = yOn P (ell2 S m) → eps (ell2 S m) Q = R.s) :
    KeyBefore (ell2 S m) w Q L := by
  classical
  have ht1 := (n_depth_line R).1
  have hw1 : y (ell2 S m) P 1 ≤ y (ell2 S m) Q 1 := by
    simpa only [y_one, lam2_one] using hweak 1 le_rfl ht1
  by_cases heq1 : y (ell2 S m) Q 1 = y (ell2 S m) P 1
  · have hepsQ : eps (ell2 S m) Q = R.s :=
      heps (by simpa only [y_one] using heq1)
    have hw : ∀ s, 1 ≤ s → s ≤ tdep R → y (ell2 S m) P s ≤ y (ell2 S m) Q s := by
      intro s hs hst
      calc
        y (ell2 S m) P s ≤ yOn Q (lam2 (ell2 S m) R.s s) := hweak s hs hst
        _ = y (ell2 S m) Q s := by unfold y; rw [hepsQ]
    have ht : y (ell2 S m) P (tdep R) < y (ell2 S m) Q (tdep R) := by
      calc
        y (ell2 S m) P (tdep R) < yOn Q (lam2 (ell2 S m) R.s (tdep R)) := hstrict
        _ = y (ell2 S m) Q (tdep R) := by unfold y; rw [hepsQ]
    have hex : ∃ r, 1 ≤ r ∧ r ≤ tdep R ∧ y (ell2 S m) P r < y (ell2 S m) Q r :=
      ⟨tdep R, ht1, le_rfl, ht⟩
    have hr := Nat.find_spec hex
    refine SKey.keyBefore_of_profile htw hLP (r := Nat.find hex)
      hr.1 hr.2.1 ?_ ?_ hr.2.2
    · intro s hs hsr
      have hst : s ≤ tdep R := by omega
      have hle := hw s hs hst
      have hnot : ¬ y (ell2 S m) P s < y (ell2 S m) Q s := by
        intro hh
        exact Nat.find_min hex hsr ⟨hs, hst, hh⟩
      exact le_antisymm (le_of_not_gt hnot) hle
    · intro _
      exact hepsQ.trans (SPrep.rec_eps R).symm
  · have hlt : y (ell2 S m) P 1 < y (ell2 S m) Q 1 := by
      rcases lt_or_eq_of_le hw1 with hh | hh
      · exact hh
      · exact (heq1 hh.symm).elim
    exact SKey.keyBefore_of_profile htw hLP (r := 1) le_rfl ht1
      (fun s hs hsr => by omega) (fun h2 => by omega) hlt

/-! ## The target -/

theorem lemma_N {S : System 2 Label} {m : ℕ+} {α : RawAssembly 2 (GluePort Label)} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop} {L P : List (PTile Label)}
    (R : Record S m P) (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hfirst : MinDepth.IsFirst (ell2 S m) w tie (MinDepth.Live S m α) L)
    (hP : P ∈ MinDepth.Live S m α) (htw : tdep R ≤ w)
    (hLP : InClass (ell2 S m) P (tdep R) L)
    (hF : R.k + 2 ≤ (replayed α (Epre R)).length)
    {X : List (PTile Label)} (hX : X ∈ MinDepth.Live S m (replayAsm α (Epre R)))
    (hXP : InClass (ell2 S m) P (tdep R) X) :
    ∃ q, q + 1 < X.length ∧ tl X q = tl P R.k ∧ tl X (q + 1) = tl R.D 0 ∧
      (∀ i, q + 2 ≤ i → i < X.length → ∀ j, j ≤ R.k → ps X i ≠ ps P j) ∧
      Xnorm R X q ∈ MinDepth.Live S m (replayAsm α (Epre R)) ∧
      (∀ i, i ≤ R.k → tl (Xnorm R X q) i = tl P i) ∧
      ps (Xnorm R X q) (R.k + 1) = ps R.D 0 ∧
      Visible (Xnorm R X q) R.k ∧
      InClass (ell2 S m) P (tdep R) (Xnorm R X q) := by
  classical
  have hEg : GrowsFrom S S.seedState (Epre R) := SPrep.rec_grows R
  have hEp : IsPath S (Epre R) := hEg.1
  have hElow : NowhereHSuccessful m (Epre R) := R.low
  have hXp : IsPath S X := hX.1.1.1
  have hlenF := n_replayed_length_le α (Epre R)
  have hlenE : (Epre R).length = R.k + 1 + (R.D.length - 1) := SPrep.rec_len R
  have hD2 : 2 ≤ R.D.length := by omega
  have hkE : R.k + 1 < (Epre R).length := by omega
  have hepsP : eps (ell2 S m) P = R.s := SPrep.rec_eps R
  have hepsE : eps (ell2 S m) (Epre R) = R.s := n_E_eps R
  have hepsX : eps (ell2 S m) X = R.s := hXP.1.trans hepsP
  obtain ⟨ht1, htline⟩ := n_depth_line R

  -- Claim U supplies a finite minimum on each fixed record-side line.
  -- The class equality supplies the same lower bound for the whole X.
  have hlines : ∀ s, 1 ≤ s → s ≤ tdep R →
      ∃ p, p ≤ R.k ∧ VisibleGlueOn (Epre R) (lam2 (ell2 S m) R.s s) p ∧
        y (ell2 S m) P s = ((mid2 (Epre R) p 1 : ℤ) : WithTop ℤ) ∧
        yOn X (lam2 (ell2 S m) R.s s) = ((mid2 (Epre R) p 1 : ℤ) : WithTop ℤ) := by
    intro s hs hst
    obtain ⟨p, hpk, _, hpE, _, _, hy⟩ := SPrep.rec_line R hbelow hD2 hs hst
    have hym : y (ell2 S m) P s = ((mid2 (Epre R) p 1 : ℤ) : WithTop ℤ) := by
      rw [n_E_mid R hD2 hpk]
      exact hy
    have hyXP : yOn X (lam2 (ell2 S m) R.s s) = y (ell2 S m) P s := by
      calc
        yOn X (lam2 (ell2 S m) R.s s) = y (ell2 S m) X s := by
          unfold y
          rw [hepsX]
        _ = y (ell2 S m) P s := hXP.2 s hs hst
    exact ⟨p, hpk, hpE, hym, hyXP.trans hym⟩

  have hmidk : mid2 (Epre R) R.k = mid2 P R.k := n_E_mid R hD2 le_rfl
  have hkline : VisibleGlueOn (Epre R) (lam2 (ell2 S m) R.s (tdep R)) R.k := by
    rw [htline, ← congrFun hmidk 0]
    exact ClaimU.visibleGlueOn_of_visible (SPrep.rec_visE R)
  obtain ⟨p, _, hpE, hyPt, hyXt⟩ := hlines (tdep R) ht1 le_rfl
  have hpk : p = R.k := SPrep.lowest_unique hEp hpE hkline
  subst p
  obtain ⟨q, hq, hqy⟩ := n_lowest_from_height hyXt

  obtain ⟨p1, hp1k, hp1raw, hyP1, hyX1raw⟩ := hlines 1 le_rfl ht1
  have hp1E : VisibleGlueOn (Epre R) (ell2 S m) p1 := by
    simpa only [lam2_one] using hp1raw
  have hyX1 : yOn X (ell2 S m) = ((mid2 (Epre R) p1 1 : ℤ) : WithTop ℤ) := by
    simpa only [lam2_one] using hyX1raw
  have hyXE : yOn X (ell2 S m) = yOn (Epre R) (ell2 S m) :=
    hyX1.trans (yOn_eq hp1E).symm
  have hyEP : yOn (Epre R) (ell2 S m) = yOn P (ell2 S m) := by
    calc
      yOn (Epre R) (ell2 S m) = ((mid2 (Epre R) p1 1 : ℤ) : WithTop ℤ) := yOn_eq hp1E
      _ = y (ell2 S m) P 1 := hyP1.symm
      _ = yOn P (ell2 S m) := y_one _ _
  have hneE : yOn (Epre R) (ell2 S m) ≠ ⊤ := yOn_ne_top_iff.mpr ⟨p1, hp1E⟩
  have hepsXE : eps (ell2 S m) X = eps (ell2 S m) (Epre R) :=
    hepsX.trans hepsE.symm

  -- Identify the directed cutoff edge of X, not just its midpoint.
  obtain ⟨v, hv, _⟩ := n_lowest_from_height hyX1
  have hdv : OutputDir X v R.s.dir := by
    have hh := n_lowest_output hXp (SPrep.ell2_odd S m) hv
    simpa only [hepsX] using hh
  have hqPline : VisibleGlueOn X (mid2 P R.k 0) q := by
    simpa only [htline] using hq
  obtain ⟨_, hdq⟩ := n_key_direction hXp (SPrep.hsucc_top hbelow hX.1)
    (SPrep.ell2_odd S m) (SPrep.rec_k_odd R) hv hdv hqPline (SPrep.rec_beyond R)
  have hqc := SPrep.outputDir_coords hdq
  have hkc := SPrep.outputDir_coords R.cut.1.2
  have hm0 : ps X q 0 + ps X (q + 1) 0 = ps P R.k 0 + ps P (R.k + 1) 0 :=
    hqPline.2.1
  have hm1 : ps X q 1 + ps X (q + 1) 1 = ps P R.k 1 + ps P (R.k + 1) 1 :=
    hqy.trans (congrFun hmidk 1)
  have hposq : ps X q = ps P R.k := by
    apply (SKey.pos_eq_iff _ _).mpr
    exact ⟨by omega, by omega⟩
  have hposq1 : ps X (q + 1) = ps P (R.k + 1) := by
    apply (SKey.pos_eq_iff _ _).mpr
    exact ⟨by omega, by omega⟩
  have hqE : tl X q = tl (Epre R) R.k :=
    SKey.tile_eq_replay hEp hX.2 (r := R.k) (j := q)
      (by omega) (by have := hq.1; unfold HasGlue at this; omega)
      (hposq.trans (SPrep.rec_ps_le R le_rfl).symm)
  have hqP : tl X q = tl P R.k := hqE.trans (SPrep.rec_tl_le R le_rfl)
  have hq1E : tl X (q + 1) = tl (Epre R) (R.k + 1) :=
    SKey.tile_eq_replay hEp hX.2 (r := R.k + 1) (j := q + 1)
      (by omega) hq.1 (hposq1.trans (SPrep.rec_ps_succ R hD2).symm)
  have hqD : tl X (q + 1) = tl R.D 0 := hq1E.trans (n_E_tl_succ R hD2)

  -- A last return to the native prefix would yield an earlier live path.
  have htail : ∀ i, q + 2 ≤ i → i < X.length →
      ∀ j, j ≤ R.k → ps X i ≠ ps P j := by
    intro i hi hiX j hj hij
    obtain ⟨c, b, hic, hcX, hbk, hcb, hlast⟩ :=
      DLastContact.last_contact_exists P X R.k i j hiX hj hij
    have hbE : b < (Epre R).length := by omega
    have hcbE : ps X c = ps (Epre R) b :=
      hcb.trans (SPrep.rec_ps_le R hbk).symm
    have hlastE : ∀ y a, c < y → y < X.length → a ≤ b → ps X y ≠ ps (Epre R) a := by
      intro y a hcy hyX hab hya
      exact hlast y a hcy hyX (by omega)
        (hya.trans (SPrep.rec_ps_le R (by omega)))
    have hQlive : DSplice.splice (Epre R) X b c ∈
        MinDepth.Live S m (replayAsm α (Epre R)) :=
      n_splice_live_replay hEg hElow hX (by omega) hcX hcbE hlastE
    have hQα : DSplice.splice (Epre R) X b c ∈ MinDepth.Live S m α :=
      n_live_before_replay hQlive
    have hweak : ∀ s, 1 ≤ s → s ≤ tdep R →
        y (ell2 S m) P s ≤
          yOn (DSplice.splice (Epre R) X b c) (lam2 (ell2 S m) R.s s) := by
      intro s hs hst
      obtain ⟨r, _, hrE, hyPr, hyXr⟩ := hlines s hs hst
      rw [hyPr]
      apply SKey.le_yOn
      apply n_splice_edge_property (pred := fun z => mid2 (Epre R) r 1 ≤ z) hbE hcX hcbE.symm
      · intro u hub huC
        exact SPrep.lowest_le hrE (by omega) huC
      · intro u hcu huX huC
        have hh := SKey.yOn_le_glue huX huC
        rw [hyXr] at hh
        exact WithTop.coe_le_coe.mp hh
    have hstrict : y (ell2 S m) P (tdep R) <
        yOn (DSplice.splice (Epre R) X b c) (lam2 (ell2 S m) R.s (tdep R)) := by
      rw [hyPt]
      apply SKey.lt_yOn
      apply n_splice_edge_property (pred := fun z => mid2 (Epre R) R.k 1 < z) hbE hcX hcbE.symm
      · intro u hub huC
        exact SPrep.lowest_lt hEp hkline (by omega) huC (by omega)
      · intro u hcu huX huC
        have hh := SPrep.lowest_lt hXp hq huX huC (by omega)
        rw [hqy] at hh
        exact hh
    have hepsQ :
        yOn (DSplice.splice (Epre R) X b c) (ell2 S m) = yOn P (ell2 S m) →
          eps (ell2 S m) (DSplice.splice (Epre R) X b c) = R.s := by
      intro hy
      exact (n_eps_splice_equal hEp hXp hQlive.1.1.1 hbE hcX hcbE.symm
        (SPrep.ell2_odd S m) hneE hyXE hepsXE (hy.trans hyEP.symm)).trans hepsE
    have hbefore := n_before_of_fixed_lines R htw hLP hweak hstrict hepsQ
    exact SKey.not_live hfirst hQα hbefore

  -- Normalize by splicing after the replayed D_0.
  have hposS : ps X (q + 1) = ps (Epre R) (R.k + 1) :=
    congrArg Prod.fst hq1E
  have hdisjN : ∀ y a, q + 1 < y → y < X.length → a ≤ R.k + 1 →
      ps X y ≠ ps (Epre R) a := by
    intro y a hqy hyX hak hya
    by_cases hak' : a ≤ R.k
    · exact htail y (by omega) hyX a hak'
        (hya.trans (SPrep.rec_ps_le R hak'))
    · have ha : a = R.k + 1 := by omega
      subst a
      have hsame : ps X y = ps X (q + 1) := hya.trans hposS.symm
      have he := hXp.2 y (q + 1) hyX hq.1 hsame
      omega
  have hNlive : DSplice.splice (Epre R) X (R.k + 1) (q + 1) ∈
      MinDepth.Live S m (replayAsm α (Epre R)) :=
    n_splice_live_replay hEg hElow hX (by omega) hq.1 hposS hdisjN
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = DSplice.splice (Epre R) X (R.k + 1) (q + 1) := ⟨_, rfl⟩
  have hZlive : Z ∈ MinDepth.Live S m (replayAsm α (Epre R)) := by
    rw [hZ]
    exact hNlive
  have hZlen : R.k + 1 < Z.length := by
    rw [hZ, DSplice.length_splice (Epre R) X (R.k + 1) (q + 1) hkE]
    omega
  have hZpre : ∀ i, i ≤ R.k + 1 → tl Z i = tl (Epre R) i := by
    intro i hi
    rw [hZ]
    exact DSplice.tl_splice_le (Epre R) X (R.k + 1) (q + 1) i hkE hi
  have hZmid : ∀ i, i ≤ R.k → mid2 Z i = mid2 (Epre R) i := by
    intro i hi
    rw [hZ]
    exact DSplice.mid2_splice_lt (Epre R) X (R.k + 1) (q + 1) i hkE (by omega)

  -- The retained E prefix contains a lowest glue for every protected line.
  -- All remaining edges are X edges, so none can be below that minimum.
  have hZfixed : ∀ s, 1 ≤ s → s ≤ tdep R →
      yOn Z (lam2 (ell2 S m) R.s s) = y (ell2 S m) P s := by
    intro s hs hst
    obtain ⟨r, hrk, hrE, hyPr, hyXr⟩ := hlines s hs hst
    rw [hyPr]
    apply le_antisymm
    · have hm := hZmid r hrk
      have hrZ : r + 1 < Z.length := by omega
      have hcZ : mid2 Z r 0 = lam2 (ell2 S m) R.s s := by
        rw [hm]
        exact hrE.2.1
      have hh := SKey.yOn_le_glue hrZ hcZ
      simpa only [hm] using hh
    · rw [hZ]
      apply SKey.le_yOn
      apply n_splice_edge_property (pred := fun z => mid2 (Epre R) r 1 ≤ z) hkE hq.1 hposS.symm
      · intro u huk huC
        exact SPrep.lowest_le hrE (by omega) huC
      · intro u hqu huX huC
        have hh := SKey.yOn_le_glue huX huC
        rw [hyXr] at hh
        exact WithTop.coe_le_coe.mp hh

  have hZeps : eps (ell2 S m) Z = R.s := by
    have hyZP : yOn Z (ell2 S m) = yOn P (ell2 S m) := by
      simpa only [lam2_one, y_one] using hZfixed 1 le_rfl ht1
    have hyZE : yOn Z (ell2 S m) = yOn (Epre R) (ell2 S m) :=
      hyZP.trans hyEP.symm
    have hh := n_eps_splice_equal hEp hXp hNlive.1.1.1 hkE hq.1 hposS.symm
      (SPrep.ell2_odd S m) hneE hyXE hepsXE (by simpa only [hZ] using hyZE)
    rw [← hZ] at hh
    exact hh.trans hepsE
  have hZvis : Visible Z R.k := by
    have hcZ : mid2 Z R.k 0 = lam2 (ell2 S m) R.s (tdep R) := by
      rw [hZmid R.k le_rfl]
      exact hkline.2.1
    have hyZ : yOn Z (lam2 (ell2 S m) R.s (tdep R)) =
        ((mid2 Z R.k 1 : ℤ) : WithTop ℤ) := by
      rw [hZmid R.k le_rfl]
      exact (hZfixed (tdep R) ht1 le_rfl).trans hyPt
    have hgZ := SKey.glueOn_of_yOn hZlen hcZ hyZ
    exact n_visible_of_lowest hZlive.1.1.1
      (SPrep.lam_odd (SPrep.ell2_odd S m) R.s (tdep R)) hgZ
  have hZclass : InClass (ell2 S m) P (tdep R) Z := by
    refine ⟨hZeps.trans hepsP.symm, ?_⟩
    intro s hs hst
    calc
      y (ell2 S m) Z s = yOn Z (lam2 (ell2 S m) R.s s) := by
        unfold y
        rw [hZeps]
      _ = y (ell2 S m) P s := hZfixed s hs hst
  have hnorm : Xnorm R X q = Z := (n_norm_splice R hD2 X q).trans hZ.symm
  refine ⟨q, hq.1, hqP, hqD, htail, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnorm]
    exact hZlive
  · intro i hi
    rw [hnorm, hZpre i (by omega)]
    exact SPrep.rec_tl_le R hi
  · rw [hnorm]
    change (tl Z (R.k + 1)).1 = (tl R.D 0).1
    rw [hZpre (R.k + 1) le_rfl, n_E_tl_succ R hD2]
  · rw [hnorm]
    exact hZvis
  · rw [hnorm]
    exact hZclass

end MW17.LemmaTN

end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.SStmt
import Lemmas.DLastContact
-/
/- Source Lemmas.SOrient; source SHA256 a2e4c203a46eb060b2d91f4265f720b73869eb76eebbf59d115dd4e78e17bb46 -/
section
set_option autoImplicit false


/-!
# Lemma S: the orientation-entry branch

UNCOMPILED proof draft for Lean 4.30.0 / the stated Mathlib revision.
-/

namespace MW17.LemmaS

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry MW17 MW17.Profile

variable {Label : Type*} [DecidableEq Label]

omit [DecidableEq Label] in
private theorem ps_of_prefix {F E : List (PTile Label)}
    (hFE : F <+: E) {i : ℕ} (hi : i < F.length) :
    ps F i = ps E i := by
  obtain ⟨T, rfl⟩ := hFE
  exact (SKey.ps_prefix (F := F) (T := T) hi).symm

omit [DecidableEq Label] in
private theorem mid2_of_prefix {F E : List (PTile Label)}
    (hFE : F <+: E) {i : ℕ} (hi : i + 1 < F.length) :
    mid2 F i = mid2 E i := by
  obtain ⟨T, rfl⟩ := hFE
  exact (SKey.mid2_prefix (F := F) (T := T) hi).symm

omit [DecidableEq Label] in
private theorem length_le_of_prefix {F E : List (PTile Label)}
    (hFE : F <+: E) : F.length ≤ E.length := by
  obtain ⟨T, rfl⟩ := hFE
  simp

/-- The orientation entry of (S-ii): the earlier record crosses the common
lowest `ℓ`-glue eastward while the current record crosses it westward. -/
theorem orient_case {S : System 2 Label} {m : ℕ+}
    {α : RawAssembly 2 (GluePort Label)} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop}
    {L P : List (PTile Label)} {R : Record S m P}
    {Y : List (PTile Label)} {P' : List (PTile Label)}
    {R' : Record S m P'} {F' : List (PTile Label)}
    (hc : SCommon S m α w tie L P R Y)
    (he : SEarlier S m α (Epre R) R' F')
    (ho : OrientEntry R R') : False := by
  classical

  rcases ho with ⟨hyPP, hs', hs⟩

  have hPpath : IsPath S P := (SPrep.rec_hsucc R).1.1
  have hP'path : IsPath S P' := (SPrep.rec_hsucc R').1.1
  have hYpath : IsPath S Y := hc.live.1.1.1

  obtain ⟨p, hpP, hdp, hpE0⟩ := SPrep.rec_p1 R
  obtain ⟨f, hfP, hdf, hfE0⟩ := SPrep.rec_p1 R'
  have hfE : VisibleGlueOn (Epre R') (ell2 S m) f := by
    simpa only [Epre] using hfE0

  /- The lowest `ℓ`-glue lies strictly before each record cut. -/
  obtain ⟨p₀, hp₀, hp₀k⟩ := R.encl.2.1
  have hpp₀ : p = p₀ := SPrep.lowest_unique hPpath hpP hp₀
  have hpk : p + 1 ≤ R.k := by omega
  have hple : p ≤ R.k := by omega

  obtain ⟨f₀, hf₀, hf₀k⟩ := R'.encl.2.1
  have hff₀ : f = f₀ := SPrep.lowest_unique hP'path hfP hf₀
  have hfk : f + 1 ≤ R'.k := by omega
  have hfle : f ≤ R'.k := by omega

  have hpY : p + 1 < Y.length := by
    have hkY : R.k + 1 < Y.length := hc.vis.1
    omega
  have hlenF := he.len
  have hfF : f < F'.length := by omega
  have hf1F : f + 1 < F'.length := by omega

  /- Equality of `y₁` identifies the midpoint height. -/
  have hmid1 : mid2 P' f 1 = mid2 P p 1 := by
    have h := hyPP
    rw [Profile.y_one (ell2 S m) P', Profile.y_one (ell2 S m) P,
      Profile.yOn_eq hfP, Profile.yOn_eq hpP] at h
    exact WithTop.coe_eq_coe.mp h

  /- The two glues have the same midpoint, but opposite directions. -/
  have hpdx : ps P (p + 1) 0 = ps P p 0 - 1 := by
    have h := (SPrep.outputDir_coords hdp).1
    rw [hs] at h
    simp only [Profile.sign] at h
    omega
  have hpdy : ps P (p + 1) 1 = ps P p 1 :=
    (SPrep.outputDir_coords hdp).2
  have hfdx : ps P' (f + 1) 0 = ps P' f 0 + 1 := by
    have h := (SPrep.outputDir_coords hdf).1
    rw [hs'] at h
    simp only [Profile.sign] at h
    omega
  have hfdy : ps P' (f + 1) 1 = ps P' f 1 :=
    (SPrep.outputDir_coords hdf).2

  have hpX : ps P p 0 + ps P (p + 1) 0 = ell2 S m := by
    simpa only [mid2, Pi.add_apply] using hpP.2.1
  have hfX : ps P' f 0 + ps P' (f + 1) 0 = ell2 S m := by
    simpa only [mid2, Pi.add_apply] using hfP.2.1
  have hmidY :
      ps P' f 1 + ps P' (f + 1) 1 =
        ps P p 1 + ps P (p + 1) 1 := by
    simpa only [mid2, Pi.add_apply] using hmid1

  have hEast : ps P p = ps P' (f + 1) := by
    exact pos_ext (by omega) (by omega)
  have hWest : ps P (p + 1) = ps P' f := by
    exact pos_ext (by omega) (by omega)

  /- `F'` contains both endpoints of its lowest glue, and agrees there with
     the record path `P'`. -/
  have hE'f : ps (Epre R') f = ps P' f := by
    simpa only [Epre] using (SPrep.rec_ps_le R' hfle)
  have hE'f1 : ps (Epre R') (f + 1) = ps P' (f + 1) := by
    simpa only [Epre] using (SPrep.rec_ps_le R' hfk)
  have hF'f : ps F' f = ps P' f := by
    calc
      ps F' f = ps (Epre R') f := ps_of_prefix he.pre hfF
      _ = ps P' f := hE'f
  have hF'f1 : ps F' (f + 1) = ps P' (f + 1) := by
    calc
      ps F' (f + 1) = ps (Epre R') (f + 1) :=
        ps_of_prefix he.pre hf1F
      _ = ps P' (f + 1) := hE'f1

  /- The current live path has the record prefix through the two cells of its
     lowest glue. -/
  have hYp : ps Y p = ps P p := by
    change (tl Y p).1 = (tl P p).1
    exact congrArg Prod.fst (hc.pre p hple)
  have hYp1 : ps Y (p + 1) = ps P (p + 1) := by
    change (tl Y (p + 1)).1 = (tl P (p + 1)).1
    exact congrArg Prod.fst (hc.pre (p + 1) hpk)

  have hYEast : ps Y p = ps F' (f + 1) := by
    calc
      ps Y p = ps P p := hYp
      _ = ps P' (f + 1) := hEast
      _ = ps F' (f + 1) := hF'f1.symm
  have hcontact₀ : ps Y (p + 1) = ps F' f := by
    calc
      ps Y (p + 1) = ps P (p + 1) := hYp1
      _ = ps P' f := hWest
      _ = ps F' f := hF'f.symm

  /- Take the last contact of `Y` with the finite prefix `F'[0..f]`. -/
  obtain ⟨b, v, hpb, hbY, hvf, hpos, hlast⟩ :=
    DLastContact.last_contact_exists F' Y f (p + 1) f hpY le_rfl hcontact₀
  have hvF : v < F'.length := by omega
  have hpb' : p < b := by omega

  have hdisj :
      ∀ y a, b < y → y < Y.length → a ≤ v → ps Y y ≠ ps F' a := by
    intro y a hy hyY hav
    exact hlast y a hy hyY (by omega)

  /- The old prefix is a low path grown from the seed. -/
  have hE'grows : GrowsFrom S S.seedState (Epre R') := by
    simpa only [Epre] using SPrep.rec_grows R'
  have hF'ne : F' ≠ [] := by
    intro hnil
    have hzero : F'.length = 0 := by simp [hnil]
    omega
  have hF'grows : GrowsFrom S S.seedState F' :=
    SKey.grows_prefix hE'grows he.pre hF'ne
  have hE'low : NowhereHSuccessful m (Epre R') := by
    simpa only [Epre] using R'.low
  have hF'low : NowhereHSuccessful m F' :=
    SKey.low_prefix hE'low he.pre

  obtain ⟨Q, hQ⟩ : ∃ Q : List (PTile Label),
      Q = DSplice.splice F' Y v b := ⟨_, rfl⟩

  have hQlive₀ :
      F'.take (v + 1) ++ Y.drop (b + 1) ∈ MinDepth.Live S m α :=
    SKey.splice_live hF'grows hF'low he.inα hc.live hvF hbY hpos hdisj
  have hQlive : Q ∈ MinDepth.Live S m α := by
    rw [hQ]
    exact hQlive₀

  /- The edge `p` is also the lowest `ℓ`-glue of `Y`. -/
  have htpos : 1 ≤ tdep R := by
    unfold tdep
    exact SKey.depth_pos (SPrep.rec_beyond R)
  have hyYP : yOn Y (ell2 S m) = yOn P (ell2 S m) := by
    have h := hc.yclass.2 1 le_rfl htpos
    rw [Profile.y_one (ell2 S m) Y, Profile.y_one (ell2 S m) P] at h
    exact h
  have hmidYP : mid2 Y p = mid2 P p := by
    unfold mid2
    rw [hYp, hYp1]
  have hpYX : mid2 Y p 0 = ell2 S m := by
    rw [hmidYP]
    exact hpP.2.1
  have hpYY :
      yOn Y (ell2 S m) = ((mid2 Y p 1 : ℤ) : WithTop ℤ) := by
    calc
      yOn Y (ell2 S m) = yOn P (ell2 S m) := hyYP
      _ = ((mid2 P p 1 : ℤ) : WithTop ℤ) := Profile.yOn_eq hpP
      _ = ((mid2 Y p 1 : ℤ) : WithTop ℤ) := by rw [hmidYP]
  have hpYvis : VisibleGlueOn Y (ell2 S m) p :=
    SKey.glueOn_of_yOn hpY hpYX hpYY

  have hE'path : IsPath S (Epre R') := by
    simpa only [Epre] using SPrep.rec_path R'
  have hE'fmid : mid2 (Epre R') f = mid2 P' f := by
    unfold mid2
    rw [hE'f, hE'f1]
  have hbaseE : mid2 (Epre R') f 1 = mid2 P p 1 := by
    calc
      mid2 (Epre R') f 1 = mid2 P' f 1 := congrFun hE'fmid 1
      _ = mid2 P p 1 := hmid1

  have hQlen :
      Q.length = v + 1 + (Y.length - (b + 1)) := by
    rw [hQ]
    exact DSplice.length_splice F' Y v b hvF

  /- Every glue of the splice on `ℓ` is strictly above the common old
     lowest glue.  Before the seam it is an `E'` glue of index `< f`; at or
     after the seam it is a `Y` glue of index `≥ b > p`. -/
  have hQabove :
      ∀ j, j + 1 < Q.length → mid2 Q j 0 = ell2 S m →
        mid2 P p 1 < mid2 Q j 1 := by
    intro j hjQ hjX
    by_cases hjv : j < v
    · have hjF : j + 1 < F'.length := by omega
      have hQF : mid2 Q j = mid2 F' j := by
        rw [hQ]
        exact DSplice.mid2_splice_lt F' Y v b j hvF hjv
      have hFE : mid2 F' j = mid2 (Epre R') j :=
        mid2_of_prefix he.pre hjF
      have hjE : j + 1 < (Epre R').length := by
        have hlen := length_le_of_prefix he.pre
        omega
      have hjXE : mid2 (Epre R') j 0 = ell2 S m := by
        calc
          mid2 (Epre R') j 0 = mid2 F' j 0 := congrFun hFE.symm 0
          _ = mid2 Q j 0 := congrFun hQF.symm 0
          _ = ell2 S m := hjX
      have hlt := SPrep.lowest_lt hE'path hfE hjE hjXE (by omega)
      calc
        mid2 P p 1 = mid2 (Epre R') f 1 := hbaseE.symm
        _ < mid2 (Epre R') j 1 := hlt
        _ = mid2 F' j 1 := congrFun hFE.symm 1
        _ = mid2 Q j 1 := congrFun hQF.symm 1
    · have hvj : v ≤ j := Nat.le_of_not_gt hjv
      have hQY : mid2 Q j = mid2 Y (b + (j - v)) := by
        rw [hQ]
        exact DSplice.mid2_splice_ge F' Y v b j hvF hpos.symm hvj
      have hrY : b + (j - v) + 1 < Y.length := by
        omega
      have hrX : mid2 Y (b + (j - v)) 0 = ell2 S m := by
        calc
          mid2 Y (b + (j - v)) 0 = mid2 Q j 0 := congrFun hQY.symm 0
          _ = ell2 S m := hjX
      have hlt := SPrep.lowest_lt hYpath hpYvis hrY hrX (by omega)
      calc
        mid2 P p 1 = mid2 Y p 1 := congrFun hmidYP.symm 1
        _ < mid2 Y (b + (j - v)) 1 := hlt
        _ = mid2 Q j 1 := congrFun hQY.symm 1

  have hQyOn :
      ((mid2 P p 1 : ℤ) : WithTop ℤ) < yOn Q (ell2 S m) :=
    SKey.lt_yOn hQabove
  have hprofile : y (ell2 S m) P 1 < y (ell2 S m) Q 1 := by
    rw [Profile.y_one (ell2 S m) P, Profile.y_one (ell2 S m) Q,
      Profile.yOn_eq hpP]
    exact hQyOn

  have hkey : KeyBefore (ell2 S m) w Q L :=
    SKey.keyBefore_of_profile
      (x2 := ell2 S m) (w := w) (t := tdep R)
      (P := P) (L := L) (Q := Q)
      hc.tw hc.inclass (r := 1) le_rfl htpos
      (fun s hs1 hsr => by omega)
      (fun hr => by omega)
      hprofile

  exact SKey.not_live hc.first hQlive hkey

end MW17.LemmaS

end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.SStmt
import Lemmas.StopGeo
-/
/- Source Lemmas.SSetup; source SHA256 8aea0c0368ca7a25009c0b580bef538156af9c5b8285de50ef83a45b9662a706 -/
section
set_option autoImplicit false


/-!
# Lemma S: line-entry setup and last contact

UNCOMPILED.  This file proves only `MW17.LemmaS.line_setup`.
-/

namespace MW17.LemmaS

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry
open MW17 MW17.Profile MW17.Curve

variable {Label : Type*} [DecidableEq Label]

/-- Vertices allowed in the auxiliary return graph: seed cells, cells of `F`,
and the prefix `P[0..p]`. -/
private def setupV (S : System 2 Label) (F P : List (PTile Label)) (p : ℕ) :
    Set MW17.Pos :=
  {x | S.seed x ≠ none ∨
    (∃ a, a < F.length ∧ ps F a = x) ∨
    ∃ a, a ≤ p ∧ ps P a = x}

/-- The auxiliary return relation.  Besides adjacency and membership in the
allowed vertex set, an edge carries the strict ray inequality required by
`StopGeo.stop_geo`.  Thus no unrelated adjacent pair in the union is admitted. -/
private def setupRel (S : System 2 Label) (F P : List (PTile Label)) (p : ℕ) :
    MW17.Pos → MW17.Pos → Prop :=
  fun x y =>
    Curve.Nbr x y ∧
    x ∈ setupV S F P p ∧
    y ∈ setupV S F P p ∧
    (x 0 + y 0 = mid2 P p 0 → mid2 P p 1 < x 1 + y 1)

private theorem setupRel_symm {S : System 2 Label} {F P : List (PTile Label)}
    {p : ℕ} {x y : MW17.Pos} (h : setupRel S F P p x y) :
    setupRel S F P p y x := by
  rcases h with ⟨hxy, hx, hy, hray⟩
  refine ⟨hxy.symm, hy, hx, ?_⟩
  intro hline
  have h := hray (by rw [add_comm]; exact hline)
  rw [add_comm]; exact h

/-- A sequence of certified edges gives reflexive-transitive reachability
between any two ordered indices. -/
private theorem rtg_segment {β : Type*} {Rr : β → β → Prop} (f : ℕ → β)
    {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ i, a ≤ i → i < b → Rr (f i) (f (i + 1))) :
    Relation.ReflTransGen Rr (f a) (f b) := by
  induction b generalizing a with
  | zero =>
      have ha : a = 0 := by omega
      subst a
      exact Relation.ReflTransGen.refl
  | succ b ih =>
      by_cases habEq : a = b + 1
      · subst a
        exact Relation.ReflTransGen.refl
      · have hab' : a ≤ b := by omega
        have hpre : Relation.ReflTransGen Rr (f a) (f b) :=
          ih (a := a) hab' (fun i hai hib => hstep i hai (by omega))
        exact hpre.tail (hstep b hab' (by omega))

private theorem epre_ps_le {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {i : ℕ} (hi : i ≤ R.k) :
    ps (Epre R) i = ps P i := by
  simpa [Epre] using SPrep.rec_ps_le R hi

private theorem epre_ps_succ_of_le {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) (hD2 : 2 ≤ R.D.length)
    {i : ℕ} (hi : i ≤ R.k) :
    ps (Epre R) (i + 1) = ps P (i + 1) := by
  rcases lt_or_eq_of_le hi with hlt | heq
  · simpa [Epre] using SPrep.rec_ps_le R (i := i + 1) (by omega)
  · subst i
    simpa [Epre] using SPrep.rec_ps_succ R hD2

private theorem epre_mid2_eq {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) (hD2 : 2 ≤ R.D.length)
    {i : ℕ} (hi : i ≤ R.k) :
    mid2 (Epre R) i = mid2 P i := by
  unfold mid2
  rw [epre_ps_le R hi, epre_ps_succ_of_le R hD2 hi]

private theorem prefix_mid2_eq {F E : List (PTile Label)}
    (hpre : F <+: E) {i : ℕ} (hi : i + 1 < F.length) :
    mid2 E i = mid2 F i := by
  obtain ⟨T, rfl⟩ := hpre
  exact SKey.mid2_prefix hi

/-- R4w plus oddness excludes any adjacent edge with a seed endpoint from the
selected vertical line. -/
private theorem seed_nbr_off_line {S : System 2 Label} {X : ℤ}
    (hodd : X % 2 = 1) (hclear : SeedClearOf S X)
    {q r : MW17.Pos} (hq : S.seed q ≠ none) (hn : Curve.Nbr q r) :
    q 0 + r 0 ≠ X := by
  intro hline
  have hc := hclear q hq
  rw [Curve.nbr_iff] at hn
  rcases hn with h | h | h | h <;> omega

/-- LINE ENTRY (i)--(iv): construct the low closed return graph, apply
`StopGeo.stop_geo`, and expose its two possible last-contact outcomes. -/
theorem line_setup {S : System 2 Label} {m : ℕ+}
    {α : RawAssembly 2 (GluePort Label)} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop}
    {L P : List (PTile Label)} {R : Record S m P}
    {Y : List (PTile Label)} {P' : List (PTile Label)}
    {R' : Record S m P'} {F' : List (PTile Label)} {s1 : ℕ}
    (hc : SCommon S m α w tie L P R Y)
    (he : SEarlier S m α (Epre R) R' F')
    (hl : LineEntry R R' s1) :
    Case2Data R F' Y s1 ∨ Case1Data R α Y := by
  classical
  rcases hl with ⟨hs1, hsR0, hsR'0, hsides, _hbefore, hstrict⟩
  have hsR : s1 ≤ Profile.depthAt (ell2 S m) R.s (mid2 P R.k 0) := by
    simpa only [tdep] using hsR0
  have hsR' : s1 ≤ Profile.depthAt (ell2 S m) R'.s (mid2 P' R'.k 0) := by
    simpa only [tdep] using hsR'0

  obtain ⟨c, hcdef⟩ :
      ∃ c, c = (replayed α (Epre R)).length := ⟨_, rfl⟩
  have hcstop : c < (Epre R).length := by
    simpa [hcdef] using hc.stop

  /- The replay cannot stop in the common prefix `0..k`. -/
  have hck1 : R.k + 1 ≤ c := by
    by_contra hkc
    have hck : c ≤ R.k := by omega
    have hcY : c < Y.length := by
      have hkY : R.k + 1 < Y.length := hc.vis.1
      omega
    obtain ⟨t, ht, hne⟩ := replayed_stop α (Epre R) hc.stop
    have ht' : α ((Epre R)[c]).1 = some t := by
      simpa [hcdef] using ht
    have hne' : t ≠ ((Epre R)[c]).2 := by
      simpa [hcdef] using hne
    have hEt : tl (Epre R) c = tl P c := by
      simpa [Epre] using SPrep.rec_tl_le R hck
    have hYE : tl Y c = tl (Epre R) c :=
      (hc.pre c hck).trans hEt.symm
    have htl : tl (Epre R) c = (Epre R)[c] := by
      simp [tl, hcstop]
    apply hc.live.2
    refine ⟨tl Y c, SP.tl_mem hcY, t, ?_, ?_⟩
    · change α (tl Y c).1 = some t
      rw [hYE, htl]
      exact ht'
    · intro heq
      apply hne'
      rw [← htl]
      exact heq.trans (congrArg Prod.snd hYE)

  have hD2 : 2 ≤ R.D.length := by
    have hlen : (Epre R).length = R.k + 1 + (R.D.length - 1) := SPrep.rec_len R
    have hkE : R.k + 1 < (Epre R).length := (SPrep.rec_visE R).1
    omega

  have hFlenE : F'.length ≤ (Epre R').length := by
    obtain ⟨T, hT⟩ := he.pre
    rw [← hT]
    simp
  have hD2' : 2 ≤ R'.D.length := by
    have hlen : (Epre R').length = R'.k + 1 + (R'.D.length - 1) := SPrep.rec_len R'
    have hkE : R'.k + 1 < (Epre R').length := (SPrep.rec_visE R').1
    omega

  have hFpos : 0 < F'.length := by have := he.len; omega
  have hFne : F' ≠ [] := List.ne_nil_of_length_pos hFpos
  have hFgrows : GrowsFrom S S.seedState F' :=
    SKey.grows_prefix (SPrep.rec_grows R') he.pre hFne
  have hFlow : NowhereHSuccessful m F' :=
    SKey.low_prefix R'.low he.pre
  have hFpath : IsPath S F' := hFgrows.1

  have hEgrows : GrowsFrom S S.seedState (Epre R) := by
    simpa [Epre] using SPrep.rec_grows R
  have hEpath : IsPath S (Epre R) := hEgrows.1
  have hPhs : HSuccessful S m P := SPrep.rec_hsucc R
  have hPgrows : GrowsFrom S S.seedState P := hPhs.1
  have hPpath : IsPath S P := hPgrows.1
  have hYhs : HSuccessful S m Y := hc.live.1
  have hYgrows : GrowsFrom S S.seedState Y := hYhs.1
  have hYpath : IsPath S Y := hYgrows.1

  /- The lowest selected-line glues of the two records. -/
  obtain ⟨p, hpk, hpP, hpE, hpdir, _hpafter, hyP⟩ :=
    SPrep.rec_line R hc.below hD2 hs1 hsR
  obtain ⟨p', hp'k, _hp'P, hp'E, _hp'dir, _hp'after, hyP'⟩ :=
    SPrep.rec_line R' hc.below hD2' hs1 hsR'

  have hlineEq :
      Profile.lam2 (ell2 S m) R'.s s1 =
        Profile.lam2 (ell2 S m) R.s s1 := by
    by_cases h1 : s1 = 1
    · subst s1
      simp [Profile.lam2]
    · rw [hsides (by omega)]

  have hpE'X :
      VisibleGlueOn (Epre R')
        (Profile.lam2 (ell2 S m) R.s s1) p' := by
    rw [← hlineEq]
    exact hp'E

  have hpp' : mid2 P p 1 < mid2 P' p' 1 := by
    have hh := hstrict
    rw [hyP, hyP'] at hh
    exact WithTop.coe_lt_coe.mp hh

  have hmidE : mid2 (Epre R) p = mid2 P p :=
    epre_mid2_eq R hD2 hpk
  have hmidE' : mid2 (Epre R') p' = mid2 P' p' :=
    epre_mid2_eq R' hD2' hp'k
  have hmidE0 := congrFun hmidE 0
  have hmidE1 := congrFun hmidE 1

  have hEp : ps (Epre R) p = ps P p := epre_ps_le R hpk
  have hEp1 : ps (Epre R) (p + 1) = ps P (p + 1) :=
    epre_ps_succ_of_le R hD2 hpk
  have hYpP : ps Y p = ps P p := by
    simpa [ps] using congrArg (fun z : PTile Label => z.1) (hc.pre p hpk)
  have hYp1P : ps Y (p + 1) = ps P (p + 1) := by
    rcases lt_or_eq_of_le hpk with hlt | heq
    · simpa [ps] using
        congrArg (fun z : PTile Label => z.1) (hc.pre (p + 1) (by omega))
    · subst p
      exact hc.succ.trans (SPrep.rec_D0 R)

  /- Least `u>p` at which `E` meets a cell of `F'`. -/
  obtain ⟨vstop, hvstop, hcell⟩ := he.cell
  have hcellc : ps F' vstop = ps (Epre R) c := by
    simpa [hcdef] using hcell
  have hHitC :
      p < c ∧ ∃ v, v < F'.length ∧ ps (Epre R) c = ps F' v :=
    ⟨by omega, vstop, hvstop, hcellc.symm⟩
  have hex :
      ∃ u, p < u ∧ ∃ v, v < F'.length ∧ ps (Epre R) u = ps F' v :=
    ⟨c, hHitC⟩
  obtain ⟨u, hudef⟩ : ∃ u, u = Nat.find hex := ⟨_, rfl⟩
  have huSpec :
      p < u ∧ ∃ v, v < F'.length ∧ ps (Epre R) u = ps F' v := by
    rw [hudef]
    exact Nat.find_spec hex
  have huMin : ∀ j, j < u →
      ¬(p < j ∧ ∃ v, v < F'.length ∧ ps (Epre R) j = ps F' v) := by
    intro j hju
    rw [hudef] at hju
    exact Nat.find_min hex hju
  have huC : u ≤ c := by
    rw [hudef]
    exact Nat.find_min' hex hHitC
  rcases huSpec with ⟨hpu, vu, hvu, heu⟩

  have hoddLine :
      Profile.lam2 (ell2 S m) R.s s1 % 2 = 1 :=
    SPrep.lam_odd (SPrep.ell2_odd S m) R.s s1
  have hclearLine :
      SeedClearOf S (Profile.lam2 (ell2 S m) R.s s1) :=
    SPrep.rec_clear_line R hs1 hsR

  /- Certified edges of `F'`: their line height is at least the earlier
record's minimum, hence strictly above `P`'s selected minimum. -/
  have hRelF : ∀ a, a + 1 < F'.length →
      setupRel S F' P p (ps F' a) (ps F' (a + 1)) := by
    intro a ha
    refine ⟨nbr_of_isPath hFpath (i := a) ha,
      Or.inr (Or.inl ⟨a, by omega, rfl⟩),
      Or.inr (Or.inl ⟨a + 1, ha, rfl⟩), ?_⟩
    intro hline
    change mid2 F' a 0 = mid2 P p 0 at hline
    change mid2 P p 1 < mid2 F' a 1
    have hFaX :
        mid2 F' a 0 = Profile.lam2 (ell2 S m) R.s s1 :=
      hline.trans hpP.2.1
    have hpref := prefix_mid2_eq he.pre ha
    have hEaX :
        mid2 (Epre R') a 0 = Profile.lam2 (ell2 S m) R.s s1 := by
      rw [hpref]
      exact hFaX
    have haE : a + 1 < (Epre R').length :=
      lt_of_lt_of_le ha hFlenE
    have hlow := SPrep.lowest_le hpE'X haE hEaX
    have hp1 := congrFun hmidE' 1
    have ha1 := congrFun hpref 1
    rw [hp1, ha1] at hlow
    exact hpp'.trans_le hlow

  /- Certified edges of `P[0..p]`: all edges on the selected line other than
edge `p` are strictly above its unique minimum. -/
  have hRelP : ∀ a, a < p →
      setupRel S F' P p (ps P a) (ps P (a + 1)) := by
    intro a ha
    have haP : a + 1 < P.length := by
      have hkP := SPrep.rec_kP R
      omega
    refine ⟨nbr_of_isPath hPpath (i := a) haP,
      Or.inr (Or.inr ⟨a, by omega, rfl⟩),
      Or.inr (Or.inr ⟨a + 1, by omega, rfl⟩), ?_⟩
    intro hline
    change mid2 P a 0 = mid2 P p 0 at hline
    change mid2 P p 1 < mid2 P a 1
    exact SPrep.lowest_lt hPpath hpP haP
      (hline.trans hpP.2.1) (by omega)

  /- Every adjacent seed edge can be lifted to `setupRel`: R4w makes its ray
condition vacuous. -/
  have hSeedEdge :
      Tile.Geometry.RestrictedEdge Tile.Geometry.Adjacent S.seed.support ≤
        setupRel S F' P p := by
    intro x y hxy
    rcases hxy with ⟨hx, hy, hadj⟩
    change S.seed x ≠ none at hx
    change S.seed y ≠ none at hy
    have hn : Curve.Nbr x y :=
      Tile.Geometry.Planar.unitStep_ofPosition_iff.mpr hadj
    refine ⟨hn, Or.inl hx, Or.inl hy, ?_⟩
    intro hline
    exfalso
    exact seed_nbr_off_line hoddLine hclearLine hx hn
      (hline.trans hpP.2.1)

  /- The two seed attachment edges. -/
  obtain ⟨qF, tF, hqF, hintF⟩ := hFgrows.2.2.2.1
  change S.seed qF = some tF at hqF
  have hqFne : S.seed qF ≠ none := by
    rw [hqF]
    simp
  have hAttachF0 : setupRel S F' P p qF (ps F' 0) := by
    have hn : Curve.Nbr qF (ps F' 0) := by
      simpa [ps] using nbr_of_interacts hintF
    refine ⟨hn, Or.inl hqFne,
      Or.inr (Or.inl ⟨0, hFpos, rfl⟩), ?_⟩
    intro hline
    exfalso
    exact seed_nbr_off_line hoddLine hclearLine hqFne hn
      (hline.trans hpP.2.1)

  obtain ⟨qP, tP, hqP, hintP⟩ := hPgrows.2.2.2.1
  change S.seed qP = some tP at hqP
  have hqPne : S.seed qP ≠ none := by
    rw [hqP]
    simp
  have hAttachP : setupRel S F' P p qP (ps P 0) := by
    have hn : Curve.Nbr qP (ps P 0) := by
      simpa [ps] using nbr_of_interacts hintP
    refine ⟨hn, Or.inl hqPne,
      Or.inr (Or.inr ⟨0, Nat.zero_le p, rfl⟩), ?_⟩
    intro hline
    exfalso
    exact seed_nbr_off_line hoddLine hclearLine hqPne hn
      (hline.trans hpP.2.1)

  have hSeedRaw :
      Relation.ReflTransGen
        (Tile.Geometry.RestrictedEdge Tile.Geometry.Adjacent S.seed.support)
        qF qP :=
    S.seed_isAssembly.2 hqFne hqPne
  have hSeedConn : Relation.ReflTransGen (setupRel S F' P p) qF qP :=
    Relation.ReflTransGen.mono hSeedEdge hSeedRaw

  have hFchain :
      Relation.ReflTransGen (setupRel S F' P p) (ps F' 0) (ps F' vu) :=
    rtg_segment (Rr := setupRel S F' P p)
      (a := 0) (b := vu) (fun i => ps F' i) (Nat.zero_le vu) (by
        intro i _ hi
        exact hRelF i (by omega))
  have hFchainRev :
      Relation.ReflTransGen (setupRel S F' P p) (ps F' vu) (ps F' 0) :=
    Tile.Geometry.reflTransGen_symm_of_symm
      (fun {_ _} h => setupRel_symm h) hFchain
  have hPchain :
      Relation.ReflTransGen (setupRel S F' P p) (ps P 0) (ps P p) :=
    rtg_segment (Rr := setupRel S F' P p)
      (a := 0) (b := p) (fun i => ps P i) (Nat.zero_le p) (by
        intro i _ hi
        exact hRelP i hi)

  have hStart :
      Relation.ReflTransGen (setupRel S F' P p)
        (ps (Epre R) u) (ps F' 0) := by
    rw [heu]
    exact hFchainRev
  have hConn1 := hStart.trans
    (Relation.ReflTransGen.single (setupRel_symm hAttachF0))
  have hConn2 := hConn1.trans hSeedConn
  have hConn3 := hConn2.trans (Relation.ReflTransGen.single hAttachP)
  have hConn4 := hConn3.trans hPchain
  have hconn :
      Relation.ReflTransGen (setupRel S F' P p)
        (ps (Epre R) u) (ps (Epre R) p) := by
    rw [hEp]
    exact hConn4

  /- The open E-arc avoids every allowed return-graph vertex. -/
  have hEV : ∀ j, p < j → j < u →
      ps (Epre R) j ∉ setupV S F' P p := by
    intro j hpj hju hV
    change S.seed (ps (Epre R) j) ≠ none ∨
      (∃ a, a < F'.length ∧ ps F' a = ps (Epre R) j) ∨
      ∃ a, a ≤ p ∧ ps P a = ps (Epre R) j at hV
    rcases hV with hseed | hF | hP
    · have hjE : j < (Epre R).length := by omega
      have hvac := hEgrows.2.2.1 (tl (Epre R) j) (SP.tl_mem hjE)
      have hnone : S.seed (ps (Epre R) j) = none := by
        simpa [ps] using hvac
      exact (hseed hnone).elim
    · rcases hF with ⟨a, ha, hpos⟩
      exact (huMin j hju ⟨hpj, a, ha, hpos.symm⟩).elim
    · rcases hP with ⟨a, ha, hpos⟩
      have haK : a ≤ R.k := by omega
      have haE : a < (Epre R).length := by omega
      have hjE : j < (Epre R).length := by omega
      have hEaP := epre_ps_le R haK
      have haeq : ps (Epre R) a = ps (Epre R) j := hEaP.trans hpos
      have := hEpath.2 a j haE hjE haeq
      omega

  /- Height bounds for the E arc and every return-graph vertex. -/
  have hElow := SPrep.grows_low hc.below hEgrows R.low
  have hlowE : ∀ j, p ≤ j → j ≤ u →
      ps (Epre R) j 1 ≤ hHeight m - 1 := by
    intro j _ hju'
    have := hElow j (by omega)
    omega

  have hFlowPos := SPrep.grows_low hc.below hFgrows hFlow
  have hPtop := SPrep.hsucc_top hc.below hPhs
  have hPlast := (SKey.hsucc_last hPhs).2
  have hlowV : ∀ x ∈ setupV S F' P p, x 1 ≤ hHeight m - 1 := by
    intro x hx
    change S.seed x ≠ none ∨
      (∃ a, a < F'.length ∧ ps F' a = x) ∨
      ∃ a, a ≤ p ∧ ps P a = x at hx
    rcases hx with hx | hx | hx
    · have := hc.below x hx
      omega
    · rcases hx with ⟨a, ha, rfl⟩
      have := hFlowPos a ha
      omega
    · rcases hx with ⟨a, ha, rfl⟩
      have htop := hPtop a (by
        have hkP := SPrep.rec_kP R
        omega)
      rw [hPlast] at htop
      omega

  /- Ray inequalities. -/
  have hrayE : ∀ j, p ≤ j → j < u →
      ps (Epre R) j 0 + ps (Epre R) (j + 1) 0 =
        ps (Epre R) p 0 + ps (Epre R) (p + 1) 0 →
      ps (Epre R) p 1 + ps (Epre R) (p + 1) 1 ≤
        ps (Epre R) j 1 + ps (Epre R) (j + 1) 1 := by
    intro j _ hju' hline
    have hjE : j + 1 < (Epre R).length := by omega
    change mid2 (Epre R) j 0 = mid2 (Epre R) p 0 at hline
    have htargetX :
        mid2 (Epre R) p 0 = Profile.lam2 (ell2 S m) R.s s1 :=
      hmidE0.trans hpP.2.1
    have hjX :
        mid2 (Epre R) j 0 = Profile.lam2 (ell2 S m) R.s s1 :=
      hline.trans htargetX
    change mid2 (Epre R) p 1 ≤ mid2 (Epre R) j 1
    exact SPrep.lowest_le hpE hjE hjX

  have hRn : ∀ x y, setupRel S F' P p x y → Curve.Nbr x y := by
    intro x y hxy
    exact hxy.1
  have hRV : ∀ x y, setupRel S F' P p x y →
      x ∈ setupV S F' P p ∧ y ∈ setupV S F' P p := by
    intro x y hxy
    exact ⟨hxy.2.1, hxy.2.2.1⟩
  have hrayR : ∀ x y, setupRel S F' P p x y →
      x 0 + y 0 = ps (Epre R) p 0 + ps (Epre R) (p + 1) 0 →
      ps (Epre R) p 1 + ps (Epre R) (p + 1) 1 < x 1 + y 1 := by
    intro x y hxy hline
    have hr := hxy.2.2.2
    change mid2 (Epre R) p 1 < x 1 + y 1
    rw [hmidE1]
    apply hr
    change x 0 + y 0 = mid2 (Epre R) p 0 at hline
    exact hline.trans hmidE0

  /- Direction and the common initial edge of Y. -/
  have hcoords := SPrep.outputDir_coords hpdir
  have hdir :
      ps (Epre R) (p + 1) 0 =
        ps (Epre R) p 0 + Profile.sign R.s := by
    rw [hEp1, hEp]
    exact hcoords.1
  have hhor : ps (Epre R) (p + 1) 1 = ps (Epre R) p 1 := by
    rw [hEp1, hEp]
    exact hcoords.2
  have hsign_all : ∀ e : Side,
      Profile.sign e = 1 ∨ Profile.sign e = -1 := by
    intro e
    cases e <;> simp [Profile.sign]
  have hsign := hsign_all R.s
  have hfe : ps Y p = ps (Epre R) p := hYpP.trans hEp.symm
  have hfe1 : ps Y (p + 1) = ps (Epre R) (p + 1) :=
    hYp1P.trans hEp1.symm

  /- The h-successful tail. -/
  have hYlast := SKey.hsucc_last hYhs
  have hpn : p + 1 ≤ Y.length - 1 := by
    have hkY : R.k + 1 < Y.length := hc.vis.1
    omega
  have hstep : ∀ j < Y.length - 1, Curve.Nbr (ps Y j) (ps Y (j + 1)) := by
    intro j hj
    exact nbr_of_isPath hYpath (i := j) (by omega)
  have hfinj : ∀ i ≤ Y.length - 1, ∀ j ≤ Y.length - 1,
      ps Y i = ps Y j → i = j := by
    intro i hi j hj hij
    exact hYpath.2 i j (by omega) (by omega) hij
  have hhigh : hHeight m ≤ ps Y (Y.length - 1) 1 := by
    rw [hYlast.2]

  obtain ⟨j, hjp, hjn, hafter, hcase⟩ :=
    MW17.StopGeo.stop_geo
      (fun i => ps (Epre R) i) (p := p) (u := u) hpu
      (fun j hjp' hju' =>
        nbr_of_isPath hEpath (i := j) (by omega))
      (fun i _ hi j _ hj hij => hEpath.2 i j (by omega) (by omega) hij)
      (setupV S F' P p) (setupRel S F' P p)
      hRn hRV hconn hEV
      (hHeight m) hlowE hlowV
      (σ := Profile.sign R.s) hsign hdir hhor hrayE hrayR
      (fun i => ps Y i) (Y.length - 1) hpn hfe hfe1 hstep hfinj hhigh

  rcases hcase with hjV | ⟨r, hpr, hru, hjr, hturn⟩
  · /- Case (2): a graph vertex.  Seed and old P-prefix vertices are
    impossible, so this is a cell of F'; take the last such Y-index. -/
    have hjY : j < Y.length := by omega
    change S.seed (ps Y j) ≠ none ∨
      (∃ a, a < F'.length ∧ ps F' a = ps Y j) ∨
      ∃ a, a ≤ p ∧ ps P a = ps Y j at hjV
    rcases hjV with hseed | hF | hP
    · have hvac := hYgrows.2.2.1 (tl Y j) (SP.tl_mem hjY)
      have hnone : S.seed (ps Y j) = none := by
        simpa [ps] using hvac
      exact (hseed hnone).elim
    · rcases hF with ⟨v, hv, hpos⟩
      have hposYF : ps Y j = ps F' v := hpos.symm
      obtain ⟨b, v', hjb, hbY, hv'b, hpos', hlast⟩ :=
        MW17.DLastContact.last_contact_exists
          F' Y (F'.length - 1) j v hjY (by omega) hposYF
      left
      refine ⟨b, v', by omega, hbY, hpos', ?_, p, hpk, hpP, by omega⟩
      intro y a hby hy ha
      exact hlast y a hby hy (by omega)
    · rcases hP with ⟨a, ha, hpos⟩
      have hYaP : ps Y a = ps P a := by
        simpa [ps] using
          congrArg (fun z : PTile Label => z.1) (hc.pre a (by omega))
      have hayj : ps Y a = ps Y j := hYaP.trans hpos
      have haj := hYpath.2 a j (by omega) hjY hayj
      omega
  · /- Case (1): an interior E-vertex, with exactly the no-later-contact and
    turn-side facts required by `Case1Data`. -/
    right
    refine ⟨p, u, r, j, hpk, hpr, hru, ?_, ?_, hjr, ?_, ?_⟩
    · simpa [hcdef] using huC
    · omega
    · intro j' hjj hj' i hip hiu
      exact hafter j' hjj (by omega) i hip hiu
    · simpa using hturn

end MW17.LemmaS

end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.SStmt
import Lemmas.CurveKit
-/
/- Source Lemmas.SCase1; source SHA256 cd9cfd4ab2d2b6f06cf0a2f41a2404fc3de9aeef61ff95f4884f9228a6ee7697 -/
section
set_option autoImplicit false


namespace MW17.LemmaS

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry MW17 MW17.Profile MW17.Curve

variable {Label : Type*} [DecidableEq Label]

private theorem tl_eq_of_take_eq
    {P Q : List (PTile Label)} {n i : ℕ}
    (h : P.take n = Q.take n) (hi : i < n) :
    tl P i = tl Q i := by
  have h' := congrArg (fun T : List (PTile Label) => T.getD i default) h
  simpa [tl, List.getD, List.getElem?_take_of_lt hi] using h'

private theorem take_Epre_prefix
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    {R : Record S m P} {r : ℕ}
    (hkr : R.k < r) (hr : r < (Epre R).length) :
    (Epre R).take (r + 1) =
      P.take (R.k + 1) ++ R.D.take (r - R.k) := by
  have hkP := SPrep.rec_kP R
  have hlenP : (P.take (R.k + 1)).length = R.k + 1 := by
    simp [List.length_take, Nat.min_eq_left (by omega : R.k + 1 ≤ P.length)]
  have hrD : r - R.k ≤ R.D.length - 1 := by
    have hlenE : (Epre R).length = R.k + 1 + (R.D.length - 1) := SPrep.rec_len R
    rw [hlenE] at hr
    omega
  have hidx :
      r + 1 = (P.take (R.k + 1)).length + (r - R.k) := by
    rw [hlenP]
    omega
  have hdrop :
      R.D.dropLast.take (r - R.k) = R.D.take (r - R.k) := by
    rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left hrD]
  unfold Epre
  rw [hidx, List.take_length_add_append, hdrop]

private theorem take_ref_prefix
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    {R : Record S m P} {r : ℕ} (hkr : R.k < r) :
    (P.take (R.k + 1) ++ R.D).take (r + 1) =
      P.take (R.k + 1) ++ R.D.take (r - R.k) := by
  have hkP := SPrep.rec_kP R
  have hlenP : (P.take (R.k + 1)).length = R.k + 1 := by
    simp [List.length_take, Nat.min_eq_left (by omega : R.k + 1 ≤ P.length)]
  have hidx :
      r + 1 = (P.take (R.k + 1)).length + (r - R.k) := by
    rw [hlenP]
    omega
  rw [hidx, List.take_length_add_append]

private theorem take_splice_prefix
    {E Y : List (PTile Label)} {r j : ℕ} (hr : r < E.length) :
    (DSplice.splice E Y r j).take (r + 1) = E.take (r + 1) := by
  unfold DSplice.splice
  have hlen : (E.take (r + 1)).length = r + 1 := by
    simp [List.length_take, Nat.min_eq_left (by omega : r + 1 ≤ E.length)]
  rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]

private theorem isPath_take
    {S : System 2 Label} {P : List (PTile Label)}
    (hP : IsPath S P) (n : ℕ) : IsPath S (P.take n) := by
  obtain ⟨T, hT⟩ := P.take_prefix n
  have hP' : IsPath S (P.take n ++ T) := by rw [hT]; exact hP
  exact SKey.isPath_prefix hP'

private theorem turn_ineq_of_sign {s : Side} {a b : ℕ}
    (hiff : a < b ↔ Profile.sign s = 1) (hne : a ≠ b) :
    (s = .plus → a < b) ∧ (s = .minus → b < a) := by
  cases s with
  | plus =>
      exact ⟨fun _ => hiff.mpr rfl, fun h => (by cases h)⟩
  | minus =>
      have hn : ¬ a < b := by
        intro hab
        have hs := hiff.mp hab
        simp [Profile.sign] at hs
      exact ⟨fun h => (by cases h), fun _ => (by omega)⟩

/-- Paper Lemma S, line-entry Case (1): the last contact lies on the record prefix `E`.
The resulting splice is an `ε`-turn candidate for `R.turn`, while both conclusions of
`R.turn` are excluded by the two original visibility hypotheses. -/
theorem line_case1 {S : System 2 Label} {m : ℕ+}
    {α : RawAssembly 2 (GluePort Label)} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop}
    {L P : List (PTile Label)} {R : Record S m P}
    {Y : List (PTile Label)}
    (hc : SCommon S m α w tie L P R Y)
    (hd : Case1Data R α Y) : False := by
  rcases hd with
    ⟨p, u, r, j, hpk, hpr, hru, huc, hj1, hpos, havoid, htau⟩

  have hEpath : IsPath S (Epre R) := SPrep.rec_path R
  have hYpath : IsPath S Y := hc.live.1.1.1
  have hkE : R.k + 1 < (Epre R).length := (SPrep.rec_visE R).1
  have hD2 : 2 ≤ R.D.length := by
    have hlenE : (Epre R).length = R.k + 1 + (R.D.length - 1) := SPrep.rec_len R
    rw [hlenE] at hkE
    omega
  have hrc : r < (replayed α (Epre R)).length := by omega
  have hrepl : (replayed α (Epre R)).length ≤ (Epre R).length := by
    obtain ⟨T, hT⟩ := replayed_prefix α (Epre R)
    have h := congrArg List.length hT
    simp only [List.length_append] at h
    omega
  have hstop := hc.stop
  have hrE : r < (Epre R).length := by omega
  have hr1E : r + 1 < (Epre R).length := by omega
  have huE : u < (Epre R).length := by omega

  -- The contact cannot occur in the native prefix `P[0..k]`.
  have hkr : R.k < r := by
    by_contra hnot
    have hrk : r ≤ R.k := by omega
    have hYrE : ps Y r = ps (Epre R) r := by
      exact congrArg Prod.fst ((hc.pre r hrk).trans (SPrep.rec_tl_le R hrk).symm)
    have hjr : j = r :=
      hYpath.2 j r (by omega) (by have : R.k + 1 < Y.length := hc.vis.1; omega)
        (hpos.trans hYrE.symm)
    subst j
    have hnext : ps Y (r + 1) = ps (Epre R) (r + 1) := by
      by_cases hrlt : r < R.k
      · have hr1k : r + 1 ≤ R.k := by omega
        exact congrArg Prod.fst ((hc.pre (r + 1) hr1k).trans (SPrep.rec_tl_le R hr1k).symm)
      · have hrEq : r = R.k := by omega
        subst r
        calc
          ps Y (R.k + 1) = ps R.D 0 := hc.succ
          _ = ps P (R.k + 1) := SPrep.rec_D0 R
          _ = ps (Epre R) (R.k + 1) := (SPrep.rec_ps_succ R hD2).symm
    exact
      (havoid (r + 1) (by omega) hj1 (r + 1) (by omega) (by omega)) hnext

  -- The agreeing contact is an equality of typed tiles because it occurs before the replay stop.
  have heq : tl Y j = tl (Epre R) r :=
    SKey.tile_eq_replay hEpath hc.comp hrc (by omega) hpos

  have hkj : R.k < j := by
    by_contra hnot
    have hjk : j ≤ R.k := by omega
    have hYjEj : tl Y j = tl (Epre R) j :=
      calc
        tl Y j = tl P j := hc.pre j hjk
        _ = tl (Epre R) j := (SPrep.rec_tl_le R hjk).symm
    have hEtile : tl (Epre R) j = tl (Epre R) r := hYjEj.symm.trans heq
    have hEpos : ps (Epre R) j = ps (Epre R) r :=
      congrArg (fun z : PTile Label => z.1) hEtile
    have hjr := hEpath.2 j r (by omega) hrE hEpos
    omega

  -- Every tile of the suffix after `Y_j` avoids `E[0..r]`.
  have hdisj :
      ∀ y a, j < y → y < Y.length → a ≤ r →
        ps Y y ≠ ps (Epre R) a := by
    intro y a hyj hyY har
    by_cases hpa : p ≤ a
    · exact havoid y hyj hyY a hpa (by omega)
    · intro hya
      have hak : a ≤ R.k := by omega
      have hYaEa : ps Y a = ps (Epre R) a := by
        exact congrArg Prod.fst ((hc.pre a hak).trans (SPrep.rec_tl_le R hak).symm)
      have hidx :=
        hYpath.2 y a hyY (by have : R.k + 1 < Y.length := hc.vis.1; omega)
          (hya.trans hYaEa.symm)
      omega

  have hPUsplice :
      HSuccessful S m (DSplice.splice (Epre R) Y r j) := by
    simpa [DSplice.splice] using
      (SP.sp_mem_PU (SPrep.rec_grows R) R.low hc.live.1 hrE (by omega) heq hdisj)

  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = r - R.k - 1 := ⟨_, rfl⟩
  have ha1 : a + 1 = r - R.k := by omega
  have haD : a + 2 ≤ R.D.length := by
    have hlenE : (Epre R).length = R.k + 1 + (R.D.length - 1) := SPrep.rec_len R
    rw [hlenE] at hr1E
    rw [ha]
    omega
  have htakeE :
      (Epre R).take (r + 1) =
        P.take (R.k + 1) ++ R.D.take (a + 1) := by
    rw [ha1]
    exact take_Epre_prefix (R := R) hkr hrE
  have hshape :
      P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1) =
        DSplice.splice (Epre R) Y r j := by
    unfold DSplice.splice
    rw [← htakeE]

  have hPU :
      HSuccessful S m
        (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) := by
    rw [hshape]
    exact hPUsplice

  -- The splice agrees with the full reference through `r` and takes the certified side edge.
  have hlenSp := DSplice.length_splice (Epre R) Y r j hrE
  have hQlen :
      r + 1 <
        (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)).length := by
    rw [hshape, hlenSp]
    omega
  have hnext :
      tl (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) (r + 1) =
        tl Y (j + 1) := by
    rw [hshape]
    simpa using
      (DSplice.tl_splice_gt (Epre R) Y r j (r + 1) hrE (by omega))
  have hQtake :
      (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)).take (r + 1) =
        (Epre R).take (r + 1) := by
    rw [hshape]
    exact take_splice_prefix hrE
  have hReftake :
      (P.take (R.k + 1) ++ R.D).take (r + 1) =
        (Epre R).take (r + 1) := by
    rw [take_ref_prefix (R := R) hkr,
      take_Epre_prefix (R := R) hkr hrE]
  have hpref :
      (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)).take (r + 1) =
        (P.take (R.k + 1) ++ R.D).take (r + 1) :=
    hQtake.trans hReftake.symm

  have hlenRef :
      (P.take (R.k + 1) ++ R.D).length = R.k + 1 + R.D.length := by
    simp [List.length_take,
      Nat.min_eq_left (by have := SPrep.rec_kP R; omega : R.k + 1 ≤ P.length)]
  have hrRef : r + 1 < (P.take (R.k + 1) ++ R.D).length := by
    rw [hlenRef]
    have hlenE : (Epre R).length = R.k + 1 + (R.D.length - 1) := SPrep.rec_len R
    rw [hlenE] at hr1E
    omega

  have hturnPath :
      IsPath S
        ((P.take (R.k + 1) ++ R.D).take (r + 1) ++
          [tl (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) (r + 1)]) := by
    have hcat :
        (P.take (R.k + 1) ++ R.D).take (r + 1) ++
            [tl (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) (r + 1)] =
          (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)).take (r + 2) := by
      rw [← hpref]
      generalize (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) = Q at hQlen ⊢
      rw [show r + 2 = (r + 1) + 1 from rfl, List.take_succ (l := Q) (i := r + 1), List.getElem?_eq_getElem hQlen]
      simp only [Option.toList_some, tl, List.getD_eq_getElem _ _ hQlen]
    rw [hcat]
    exact isPath_take hPU.1.1 (r + 2)

  have hRefE2 :
      (P.take (R.k + 1) ++ R.D).take (r + 2) =
        (Epre R).take (r + 2) := by
    rw [take_ref_prefix (R := R) (r := r + 1) (by omega),
      take_Epre_prefix (R := R) (r := r + 1) (by omega) hr1E]
  have hRefPos :
      ∀ q, q < r + 2 →
        ps (P.take (R.k + 1) ++ R.D) q = ps (Epre R) q := by
    intro q hq
    exact congrArg (fun z : PTile Label => z.1)
      (tl_eq_of_take_eq hRefE2 hq)
  have hxpos :
      (tl (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1))
          (r + 1)).1 = ps Y (j + 1) :=
    congrArg (fun z : PTile Label => z.1) hnext

  have haNbr : Nbr (ps (Epre R) r) (ps (Epre R) (r - 1)) :=
    by
      have h := nbr_of_isPath hEpath (i := r - 1) (by omega)
      rw [show r - 1 + 1 = r by omega] at h
      exact h.symm
  have hbNbr : Nbr (ps (Epre R) r) (ps (Epre R) (r + 1)) :=
    nbr_of_isPath hEpath (i := r) hr1E
  have hb'Nbr : Nbr (ps (Epre R) r) (ps Y (j + 1)) := by
    have h := nbr_of_isPath hYpath (i := j) hj1
    rw [hpos] at h
    exact h
  have hab : ps (Epre R) (r - 1) ≠ ps (Epre R) (r + 1) := by
    intro h
    have hidx := hEpath.2 (r - 1) (r + 1) (by omega) (by omega) h
    omega
  have hab' : ps (Epre R) (r - 1) ≠ ps Y (j + 1) :=
    (havoid (j + 1) (by omega) hj1 (r - 1) (by omega) (by omega)).symm
  have hbb' : ps (Epre R) (r + 1) ≠ ps Y (j + 1) :=
    (havoid (j + 1) (by omega) hj1 (r + 1) (by omega) (by omega)).symm

  have htauRefE :
      0 < tauIndex
        (ps (Epre R) (r - 1) - ps (Epre R) r)
        (ps (Epre R) (r + 1) - ps (Epre R) r) :=
    SKey.tau_pos haNbr hbNbr hab
  have htauActE :
      0 < tauIndex
        (ps (Epre R) (r - 1) - ps (Epre R) r)
        (ps Y (j + 1) - ps (Epre R) r) :=
    SKey.tau_pos haNbr hb'Nbr hab'
  have htauNe :
      tauIndex
          (ps (Epre R) (r - 1) - ps (Epre R) r)
          (ps (Epre R) (r + 1) - ps (Epre R) r) ≠
        tauIndex
          (ps (Epre R) (r - 1) - ps (Epre R) r)
          (ps Y (j + 1) - ps (Epre R) r) :=
    SKey.tau_ne haNbr hbNbr hb'Nbr hab hab' hbb'
  have hcmpE := turn_ineq_of_sign htau htauNe

  have htauRef :
      0 < tauIndex
        (ps (P.take (R.k + 1) ++ R.D) (r - 1) -
          ps (P.take (R.k + 1) ++ R.D) r)
        (ps (P.take (R.k + 1) ++ R.D) (r + 1) -
          ps (P.take (R.k + 1) ++ R.D) r) := by
    rw [hRefPos (r - 1) (by omega), hRefPos r (by omega),
      hRefPos (r + 1) (by omega)]
    exact htauRefE
  have htauAct :
      0 < tauIndex
        (ps (P.take (R.k + 1) ++ R.D) (r - 1) -
          ps (P.take (R.k + 1) ++ R.D) r)
        ((tl (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1))
            (r + 1)).1 - ps (P.take (R.k + 1) ++ R.D) r) := by
    rw [hRefPos (r - 1) (by omega), hRefPos r (by omega), hxpos]
    exact htauActE
  have hcmp :
      match R.s with
      | .plus =>
          tauIndex
              (ps (P.take (R.k + 1) ++ R.D) (r - 1) -
                ps (P.take (R.k + 1) ++ R.D) r)
              (ps (P.take (R.k + 1) ++ R.D) (r + 1) -
                ps (P.take (R.k + 1) ++ R.D) r) <
            tauIndex
              (ps (P.take (R.k + 1) ++ R.D) (r - 1) -
                ps (P.take (R.k + 1) ++ R.D) r)
              ((tl (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1))
                  (r + 1)).1 - ps (P.take (R.k + 1) ++ R.D) r)
      | .minus =>
          tauIndex
              (ps (P.take (R.k + 1) ++ R.D) (r - 1) -
                ps (P.take (R.k + 1) ++ R.D) r)
              ((tl (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1))
                  (r + 1)).1 - ps (P.take (R.k + 1) ++ R.D) r) <
            tauIndex
              (ps (P.take (R.k + 1) ++ R.D) (r - 1) -
                ps (P.take (R.k + 1) ++ R.D) r)
              (ps (P.take (R.k + 1) ++ R.D) (r + 1) -
                ps (P.take (R.k + 1) ++ R.D) r) := by
    rw [hRefPos (r - 1) (by omega), hRefPos r (by omega),
      hRefPos (r + 1) (by omega), hxpos]
    cases hs : R.s
    · exact hcmpE.1 hs
    · exact hcmpE.2 hs

  have hlocal :
      match R.s with
      | .plus =>
          RightTurnAt S (P.take (R.k + 1) ++ R.D) r
            (tl (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1))
              (r + 1))
      | .minus =>
          LeftTurnAt S (P.take (R.k + 1) ++ R.D) r
            (tl (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1))
              (r + 1)) := by
    cases hs : R.s with
    | plus =>
        simp only [hs] at hcmp ⊢
        exact ⟨by omega, hrRef, hturnPath, htauRef, hcmp⟩
    | minus =>
        simp only [hs] at hcmp ⊢
        exact ⟨by omega, hrRef, hturnPath, htauAct, hcmp⟩

  have hTurns :
      TurnsFrom S R.s
        (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1))
        (P.take (R.k + 1) ++ R.D) :=
    ⟨r, hQlen, hpref, hlocal⟩

  have hR3 := R.turn (Y.drop (j + 1)) a haD hPU hTurns

  -- The retained cutoff glue is still visible in the splice.
  have hpre0 : ps Y R.k = ps (Epre R) R.k := by
    exact congrArg (fun z : PTile Label => z.1)
      ((hc.pre R.k le_rfl).trans (SPrep.rec_tl_le R le_rfl).symm)
  have hpre1 : ps Y (R.k + 1) = ps (Epre R) (R.k + 1) := by
    calc
      ps Y (R.k + 1) = ps R.D 0 := hc.succ
      _ = ps P (R.k + 1) := SPrep.rec_D0 R
      _ = ps (Epre R) (R.k + 1) := (SPrep.rec_ps_succ R hD2).symm
  have hvisSplice : Visible (DSplice.splice (Epre R) Y r j) R.k :=
    DSplice.splice_visible (Epre R) Y r j R.k hrE hpos.symm hkr hkj
      hpre0 hpre1 (SPrep.rec_visE R) hc.vis
  have hvisH :
      Visible
        (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) R.k := by
    rw [hshape]
    exact hvisSplice

  -- No glue of the splice on `ℓ` can lie below `P`'s lowest `ℓ`-glue.
  obtain ⟨p1, hpP, hdirP, hpE⟩ := SPrep.rec_p1 R
  obtain ⟨v, hvP, hvk⟩ := R.encl.2.1
  have hvp1 : v = p1 :=
    SPrep.lowest_unique (SPrep.rec_hsucc R).1.1 hvP hpP
  subst v
  have hp1k : p1 + 1 ≤ R.k := hvk
  have hpMid : mid2 (Epre R) p1 = mid2 P p1 := by
    unfold mid2
    show ps (Epre R) p1 + ps (Epre R) (p1 + 1) = _
    rw [show ps (Epre R) p1 = ps P p1 from SPrep.rec_ps_le R (by omega),
      show ps (Epre R) (p1 + 1) = ps P (p1 + 1) from SPrep.rec_ps_le R hp1k]
  have h1t : 1 ≤ tdep R := by
    unfold tdep
    exact SKey.depth_pos (SPrep.rec_beyond R)
  have hyOn : yOn Y (ell2 S m) = yOn P (ell2 S m) := by
    have hy := hc.yclass.2 1 le_rfl h1t
    simpa only [Profile.y_one] using hy

  have hnoLower :
      ¬ LowerVisibleGlueOnEll S m
        (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) P := by
    rintro ⟨g, hgH, hbelow⟩
    have hstrict := hbelow p1 hpP
    have hbound :
        mid2 P p1 1 ≤
          mid2 (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) g 1 := by
      by_cases hgr : g < r
      · have hmid :
            mid2 (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) g =
              mid2 (Epre R) g := by
          rw [hshape]
          exact DSplice.mid2_splice_lt (Epre R) Y r j g hrE hgr
        have hgE : g + 1 < (Epre R).length := by omega
        have hlineE : mid2 (Epre R) g 0 = ell2 S m := by
          rw [← congrFun hmid 0]
          exact hgH.2.1
        have hle := SPrep.lowest_le hpE hgE hlineE
        calc
          mid2 P p1 1 = mid2 (Epre R) p1 1 := (congrFun hpMid 1).symm
          _ ≤ mid2 (Epre R) g 1 := hle
          _ = mid2
              (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) g 1 :=
            (congrFun hmid 1).symm
      · have hrg : r ≤ g := by omega
        obtain ⟨q, hq⟩ : ∃ q : ℕ, q = j + (g - r) := ⟨_, rfl⟩
        have hmid :
            mid2 (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) g =
              mid2 Y q := by
          rw [hshape, hq]
          exact DSplice.mid2_splice_ge (Epre R) Y r j g hrE hpos.symm hrg
        have hqY : q + 1 < Y.length := by
          have hgLen : g + 1 < (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)).length := hgH.1
          rw [hshape, hlenSp] at hgLen
          rw [hq]
          omega
        have hlineY : mid2 Y q 0 = ell2 S m := by
          rw [← congrFun hmid 0]
          exact hgH.2.1
        have hleTop := SKey.yOn_le_glue hqY hlineY
        rw [hyOn, Profile.yOn_eq hpP] at hleTop
        have hle : mid2 P p1 1 ≤ mid2 Y q 1 := WithTop.coe_le_coe.1 hleTop
        calc
          mid2 P p1 1 ≤ mid2 Y q 1 := hle
          _ = mid2
              (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) g 1 :=
            (congrFun hmid 1).symm
    exact (not_lt_of_ge hbound) hstrict

  rcases hR3 with hnv | hlow
  · exact hnv hvisH
  · exact hnoLower hlow

end MW17.LemmaS

end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.SStmt
-/
/- Source Lemmas.SCase2; source SHA256 4d88ceb30ad2785b43951c5db6048156192b4b8e2132718754d7babff4d21274 -/
section
set_option autoImplicit false


namespace MW17.LemmaS

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry MW17 MW17.Profile

variable {Label : Type*} [DecidableEq Label]

/-! Small list/prefix adapters used below. -/

omit [DecidableEq Label] in
theorem ps_eq_of_prefix {F E : List (PTile Label)} (hpre : F <+: E) {i : ℕ}
    (hi : i < F.length) :
    ps E i = ps F i := by
  obtain ⟨T, hT⟩ := hpre
  rw [← hT]
  exact SKey.ps_prefix hi

omit [DecidableEq Label] in
theorem mid2_eq_of_prefix {F E : List (PTile Label)} (hpre : F <+: E) {i : ℕ}
    (hi : i + 1 < F.length) :
    mid2 E i = mid2 F i := by
  obtain ⟨T, hT⟩ := hpre
  rw [← hT]
  exact SKey.mid2_prefix hi

/-- The record prefix agrees positionwise with `P` through `k+1`; the endpoint uses `D₀`. -/
theorem rec_ps_le_succ {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) (hD2 : 2 ≤ R.D.length) {i : ℕ} (hi : i ≤ R.k + 1) :
    ps (Epre R) i = ps P i := by
  by_cases hik : i ≤ R.k
  · simpa [Epre] using SPrep.rec_ps_le R hik
  · have hieq : i = R.k + 1 := by omega
    subst i
    simpa [Epre] using SPrep.rec_ps_succ R hD2

/-- A glue of the record prefix at an index at most `k` is the corresponding glue of `P`. -/
theorem rec_mid2_le_cut {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) (hD2 : 2 ≤ R.D.length) {i : ℕ} (hi : i ≤ R.k) :
    mid2 (Epre R) i = mid2 P i := by
  unfold mid2
  rw [rec_ps_le_succ R hD2 (i := i) (by omega),
    rec_ps_le_succ R hD2 (i := i + 1) (by omega)]

/-- The common prefix hypotheses in `SCommon` identify the whole glue at every `p ≤ k`. -/
theorem common_mid2 {S : System 2 Label} {m : ℕ+}
    {α : RawAssembly 2 (GluePort Label)} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop}
    {L P : List (PTile Label)} {R : Record S m P} {Y : List (PTile Label)}
    (hc : SCommon S m α w tie L P R Y) {p : ℕ} (hp : p ≤ R.k) :
    mid2 Y p = mid2 P p := by
  have hp0 : ps Y p = ps P p := by
    simpa [ps] using congrArg Prod.fst (hc.pre p hp)
  have hp1 : ps Y (p + 1) = ps P (p + 1) := by
    by_cases hpk : p < R.k
    · simpa [ps] using congrArg Prod.fst (hc.pre (p + 1) (by omega))
    · have hpeq : p = R.k := by omega
      subst p
      exact hc.succ.trans (SPrep.rec_D0 R)
  unfold mid2
  rw [hp0, hp1]

/-- A lowest glue of `P` at an index `p ≤ k` is also the lowest glue of `Y` on that line. -/
theorem common_visibleGlueOn {S : System 2 Label} {m : ℕ+}
    {α : RawAssembly 2 (GluePort Label)} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop}
    {L P : List (PTile Label)} {R : Record S m P} {Y : List (PTile Label)}
    (hc : SCommon S m α w tie L P R Y) {s p : ℕ}
    (hs1 : 1 ≤ s) (hst : s ≤ tdep R) (hp : p ≤ R.k)
    (hpP : VisibleGlueOn P (lam2 (ell2 S m) R.s s) p)
    (hyP : y (ell2 S m) P s = ((mid2 P p 1 : ℤ) : WithTop ℤ)) :
    VisibleGlueOn Y (lam2 (ell2 S m) R.s s) p := by
  have hmid := common_mid2 hc hp
  have hpY : p + 1 < Y.length := by
    have hk : R.k + 1 < Y.length := hc.vis.1
    omega
  have hline : mid2 Y p 0 = lam2 (ell2 S m) R.s s := by
    rw [congrFun hmid 0]
    exact hpP.2.1
  have hepsY : eps (ell2 S m) Y = R.s :=
    hc.yclass.1.trans (SPrep.rec_eps R)
  have hclass := hc.yclass.2 s hs1 hst
  have hyP' := hyP
  unfold Profile.y at hclass hyP'
  rw [hepsY, SPrep.rec_eps R] at hclass
  rw [SPrep.rec_eps R] at hyP'
  have hyY : yOn Y (lam2 (ell2 S m) R.s s) =
      ((mid2 Y p 1 : ℤ) : WithTop ℤ) := by
    calc
      yOn Y (lam2 (ell2 S m) R.s s) =
          yOn P (lam2 (ell2 S m) R.s s) := hclass
      _ = ((mid2 P p 1 : ℤ) : WithTop ℤ) := hyP'
      _ = ((mid2 Y p 1 : ℤ) : WithTop ℤ) := by
        rw [congrFun hmid 1]
  exact SKey.glueOn_of_yOn hpY hline hyY

omit [DecidableEq Label] in
/-- Every glue of a splice is either a prefix glue or a suffix glue; transfer a weak
lower-height bound across that dichotomy. -/
theorem splice_glue_le {F Y : List (PTile Label)} {v b : ℕ} {X c : ℤ}
    (hv : v < F.length) (hpos : ps Y b = ps F v)
    (hF : ∀ j, j + 1 < F.length → mid2 F j 0 = X → c ≤ mid2 F j 1)
    (hY : ∀ j, b ≤ j → j + 1 < Y.length → mid2 Y j 0 = X → c ≤ mid2 Y j 1) :
    ∀ j, j + 1 < (DSplice.splice F Y v b).length →
      mid2 (DSplice.splice F Y v b) j 0 = X →
      c ≤ mid2 (DSplice.splice F Y v b) j 1 := by
  intro j hj hline
  by_cases hjv : j < v
  · have hm := DSplice.mid2_splice_lt F Y v b j hv hjv
    rw [hm] at hline ⊢
    exact hF j (by omega) hline
  · have hvj : v ≤ j := by omega
    have hlen := DSplice.length_splice F Y v b hv
    have hjY : b + (j - v) + 1 < Y.length := by omega
    have hm := DSplice.mid2_splice_ge F Y v b j hv hpos.symm hvj
    rw [hm] at hline ⊢
    exact hY (b + (j - v)) (by omega) hjY hline

omit [DecidableEq Label] in
/-- Strict version of `splice_glue_le`. -/
theorem splice_glue_lt {F Y : List (PTile Label)} {v b : ℕ} {X c : ℤ}
    (hv : v < F.length) (hpos : ps Y b = ps F v)
    (hF : ∀ j, j + 1 < F.length → mid2 F j 0 = X → c < mid2 F j 1)
    (hY : ∀ j, b ≤ j → j + 1 < Y.length → mid2 Y j 0 = X → c < mid2 Y j 1) :
    ∀ j, j + 1 < (DSplice.splice F Y v b).length →
      mid2 (DSplice.splice F Y v b) j 0 = X →
      c < mid2 (DSplice.splice F Y v b) j 1 := by
  intro j hj hline
  by_cases hjv : j < v
  · have hm := DSplice.mid2_splice_lt F Y v b j hv hjv
    rw [hm] at hline ⊢
    exact hF j (by omega) hline
  · have hvj : v ≤ j := by omega
    have hlen := DSplice.length_splice F Y v b hv
    have hjY : b + (j - v) + 1 < Y.length := by omega
    have hm := DSplice.mid2_splice_ge F Y v b j hv hpos.symm hvj
    rw [hm] at hline ⊢
    exact hY (b + (j - v)) (by omega) hjY hline

/-- The stopped replay has already passed the native prefix `P[0..k]`. -/
theorem stop_ge_cut {S : System 2 Label} {m : ℕ+}
    {α : RawAssembly 2 (GluePort Label)} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop}
    {L P : List (PTile Label)} {R : Record S m P} {Y : List (PTile Label)}
    (hc : SCommon S m α w tie L P R Y) :
    R.k + 1 ≤ (replayed α (Epre R)).length := by
  classical
  obtain ⟨c, hcdef⟩ : ∃ c, c = (replayed α (Epre R)).length := ⟨_, rfl⟩
  rw [← hcdef]
  have hstop : c < (Epre R).length := by
    rw [hcdef]
    exact hc.stop
  by_contra h
  have hck : c ≤ R.k := by omega
  have hcY : c < Y.length := by
    have hk : R.k + 1 < Y.length := hc.vis.1
    omega
  obtain ⟨t, ht0, hne0⟩ := replayed_stop α (Epre R) hc.stop
  have ht : α (ps (Epre R) c) = some t := by
    rw [hcdef]
    unfold ps tl
    rw [List.getD_eq_getElem _ _ hc.stop]
    exact ht0
  have hne : t ≠ (tl (Epre R) c).2 := by
    rw [hcdef]
    unfold tl
    rw [List.getD_eq_getElem _ _ hc.stop]
    exact hne0
  have htl : tl Y c = tl (Epre R) c := by
    calc
      tl Y c = tl P c := hc.pre c hck
      _ = tl (Epre R) c := by
        simpa [Epre] using (SPrep.rec_tl_le R hck).symm
  apply hc.live.2
  refine ⟨tl Y c, SP.tl_mem hcY, t, ?_, ?_⟩
  · change α (ps Y c) = some t
    have hps : ps Y c = ps (Epre R) c := by
      simpa [ps] using congrArg Prod.fst htl
    rw [hps]
    exact ht
  · simpa [htl] using hne

/-! ## Lemma S, line-entry case (2) -/

theorem line_case2 {S : System 2 Label} {m : ℕ+}
    {α : RawAssembly 2 (GluePort Label)} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop} {L P : List (PTile Label)}
    {R : Record S m P} {Y : List (PTile Label)} {P' : List (PTile Label)}
    {R' : Record S m P'} {F' : List (PTile Label)} {s1 : ℕ}
    (hc : SCommon S m α w tie L P R Y)
    (he : SEarlier S m α (Epre R) R' F')
    (hl : LineEntry R R' s1) (hd : Case2Data R F' Y s1) : False := by
  classical
  unfold LineEntry at hl
  unfold Case2Data at hd
  obtain ⟨hs1, hsRt, hsR't, hsign, hbefore, hentry⟩ := hl
  obtain ⟨b, v, hv, hb, hpos, hdisj, p, hpk, hpP, hpb⟩ := hd

  have hFlen : F'.length ≤ (Epre R').length := he.pre.length_le
  have hFne : F' ≠ [] := by
    intro hnil
    have hlen := he.len
    rw [hnil] at hlen
    simp at hlen
  have hFgrows : GrowsFrom S S.seedState F' :=
    SKey.grows_prefix (SPrep.rec_grows R') he.pre hFne
  have hFlow : NowhereHSuccessful m F' :=
    SKey.low_prefix R'.low he.pre
  have hdisj' : ∀ y a, b < y → y < Y.length → a ≤ v → ps Y y ≠ ps F' a := by
    intro y a hy hyY hav
    exact hdisj y a hy hyY (by omega)
  have hQlive : DSplice.splice F' Y v b ∈ MinDepth.Live S m α := by
    simpa [DSplice.splice] using
      (SKey.splice_live hFgrows hFlow he.inα hc.live hv hb hpos hdisj')
  have hQpath : IsPath S (DSplice.splice F' Y v b) := hQlive.1.1.1

  have hstopge := stop_ge_cut hc
  have hlenR : (Epre R).length = R.k + 1 + (R.D.length - 1) := by
    simpa [Epre] using SPrep.rec_len R
  have hD2 : 2 ≤ R.D.length := by
    have hkE : R.k + 1 < (Epre R).length := (SPrep.rec_visE R).1
    omega

  have hlenR' : (Epre R').length = R'.k + 1 + (R'.D.length - 1) := by
    simpa [Epre] using SPrep.rec_len R'
  have hD2' : 2 ≤ R'.D.length := by
    have hkE : R'.k + 1 < (Epre R').length := (SPrep.rec_visE R').1
    omega

  have hline_eq (s : ℕ) (hs : 1 ≤ s) (hss : s ≤ s1) :
      lam2 (ell2 S m) R'.s s = lam2 (ell2 S m) R.s s := by
    by_cases hsone : s = 1
    · subst s
      simp [Profile.lam2_one]
    · have hs12 : 2 ≤ s1 := by omega
      rw [hsign hs12]

  obtain ⟨p0, hp0k, hp0P, hp0E, hp0dir, hpafter, hyRs1⟩ :=
    SPrep.rec_line R hc.below hD2 hs1 hsRt
  have hp0eq : p0 = p :=
    SPrep.lowest_unique (SPrep.rec_hsucc R).1.1 hp0P hpP
  subst p0

  /- Every profile line up to `s1` is weakly raised by the splice. -/
  have hQlower : ∀ s, 1 ≤ s → s ≤ s1 →
      y (ell2 S m) P s ≤
        yOn (DSplice.splice F' Y v b) (lam2 (ell2 S m) R.s s) := by
    intro s hs hss
    have hstR : s ≤ tdep R := by omega
    have hstR' : s ≤ tdep R' := by omega
    obtain ⟨g, hgk, hgP, hgE, hgdir, hgafter, hyg⟩ :=
      SPrep.rec_line R hc.below hD2 hs hstR
    obtain ⟨g', hg'k, hg'P, hg'E, hg'dir, hg'after, hyg'⟩ :=
      SPrep.rec_line R' hc.below hD2' hs hstR'
    have hlines := hline_eq s hs hss
    have hbase : ((mid2 P g 1 : ℤ) : WithTop ℤ) ≤
        ((mid2 P' g' 1 : ℤ) : WithTop ℤ) := by
      by_cases hlast : s = s1
      · subst s
        have hh := hentry
        rw [hyg, hyg'] at hh
        exact le_of_lt hh
      · have hh := hbefore s hs (by omega)
        rw [hyg', hyg] at hh
        exact le_of_eq hh.symm
    have hFbound : ∀ j, j + 1 < F'.length →
        mid2 F' j 0 = lam2 (ell2 S m) R.s s →
        mid2 P g 1 ≤ mid2 F' j 1 := by
      intro j hj hjline
      have hm := mid2_eq_of_prefix he.pre hj
      have hjE : j + 1 < (Epre R').length := by omega
      have hjlineE : mid2 (Epre R') j 0 = lam2 (ell2 S m) R'.s s := by
        calc
          mid2 (Epre R') j 0 = mid2 F' j 0 := congrFun hm 0
          _ = lam2 (ell2 S m) R.s s := hjline
          _ = lam2 (ell2 S m) R'.s s := hlines.symm
      have hlow := SPrep.lowest_le hg'E hjE hjlineE
      have hrecg' := rec_mid2_le_cut R' hD2' hg'k
      have hlowP' : mid2 P' g' 1 ≤ mid2 (Epre R') j 1 := by
        rw [← (congrFun hrecg' 1)]
        exact hlow
      have hco : ((mid2 P g 1 : ℤ) : WithTop ℤ) ≤
          ((mid2 (Epre R') j 1 : ℤ) : WithTop ℤ) :=
        hbase.trans (WithTop.coe_le_coe.2 hlowP')
      rw [congrFun hm 1] at hco
      exact WithTop.coe_le_coe.1 hco
    have hepsY : eps (ell2 S m) Y = R.s :=
      hc.yclass.1.trans (SPrep.rec_eps R)
    have hYbound : ∀ j, b ≤ j → j + 1 < Y.length →
        mid2 Y j 0 = lam2 (ell2 S m) R.s s →
        mid2 P g 1 ≤ mid2 Y j 1 := by
      intro j hbj hj hjline
      have hle := SKey.yOn_le_glue hj hjline
      have hclass := hc.yclass.2 s hs hstR
      have hyPline := hyg
      unfold Profile.y at hclass hyPline
      rw [hepsY, SPrep.rec_eps R] at hclass
      rw [SPrep.rec_eps R] at hyPline
      have hyEq : yOn Y (lam2 (ell2 S m) R.s s) =
          ((mid2 P g 1 : ℤ) : WithTop ℤ) := hclass.trans hyPline
      rw [hyEq] at hle
      exact WithTop.coe_le_coe.1 hle
    rw [hyg]
    exact SKey.le_yOn
      (splice_glue_le hv hpos hFbound hYbound)

  /- On the distinguished line `s1`, both halves of the splice are strictly above
  `P`'s minimum. -/
  obtain ⟨g', hg'k, hg'P, hg'E, hg'dir, hg'after, hyR's1⟩ :=
    SPrep.rec_line R' hc.below hD2' hs1 hsR't
  have hlines1 := hline_eq s1 hs1 le_rfl
  have hbaseStrict : ((mid2 P p 1 : ℤ) : WithTop ℤ) <
      ((mid2 P' g' 1 : ℤ) : WithTop ℤ) := by
    have hh := hentry
    rw [hyRs1, hyR's1] at hh
    exact hh
  have hFstrict : ∀ j, j + 1 < F'.length →
      mid2 F' j 0 = lam2 (ell2 S m) R.s s1 →
      mid2 P p 1 < mid2 F' j 1 := by
    intro j hj hjline
    have hm := mid2_eq_of_prefix he.pre hj
    have hjE : j + 1 < (Epre R').length := by omega
    have hjlineE : mid2 (Epre R') j 0 = lam2 (ell2 S m) R'.s s1 := by
      calc
        mid2 (Epre R') j 0 = mid2 F' j 0 := congrFun hm 0
        _ = lam2 (ell2 S m) R.s s1 := hjline
        _ = lam2 (ell2 S m) R'.s s1 := hlines1.symm
    have hlow := SPrep.lowest_le hg'E hjE hjlineE
    have hrecg' := rec_mid2_le_cut R' hD2' hg'k
    have hlowP' : mid2 P' g' 1 ≤ mid2 (Epre R') j 1 := by
      rw [← (congrFun hrecg' 1)]
      exact hlow
    have hco : ((mid2 P p 1 : ℤ) : WithTop ℤ) <
        ((mid2 (Epre R') j 1 : ℤ) : WithTop ℤ) :=
      lt_of_lt_of_le hbaseStrict (WithTop.coe_le_coe.2 hlowP')
    rw [congrFun hm 1] at hco
    exact WithTop.coe_lt_coe.1 hco
  have hpY := common_visibleGlueOn hc hs1 hsRt hpk hpP hyRs1
  have hcommonp := common_mid2 hc hpk
  have hYstrict : ∀ j, b ≤ j → j + 1 < Y.length →
      mid2 Y j 0 = lam2 (ell2 S m) R.s s1 →
      mid2 P p 1 < mid2 Y j 1 := by
    intro j hbj hj hjline
    have hlt := SPrep.lowest_lt hc.live.1.1.1 hpY hj hjline (by omega)
    rw [congrFun hcommonp 1] at hlt
    exact hlt
  have hQstrict : y (ell2 S m) P s1 <
      yOn (DSplice.splice F' Y v b) (lam2 (ell2 S m) R.s s1) := by
    rw [hyRs1]
    exact SKey.lt_yOn
      (splice_glue_lt hv hpos hFstrict hYstrict)

  /- First key entry: if it is already strict, the first-live property is contradicted. -/
  have hle1 : y (ell2 S m) P 1 ≤
      y (ell2 S m) (DSplice.splice F' Y v b) 1 := by
    have h := hQlower 1 le_rfl (by omega)
    simpa only [Profile.y_one, Profile.lam2_one] using h
  rcases lt_or_eq_of_le hle1 with hlt1 | heq1
  · have hkey := SKey.keyBefore_of_profile
      (x2 := ell2 S m) (P := P) (L := L) (Q := DSplice.splice F' Y v b)
      hc.tw hc.inclass (r := 1) le_rfl (by omega)
      (fun s hs hsr => by omega) (fun hr => by omega) hlt1
    exact SKey.not_live hc.first hQlive hkey
  · /- Equality on `l` forces `s1 ≥ 2`, hence the two records have the same sign. -/
    have hs12 : 2 ≤ s1 := by
      by_contra h
      have hs1eq : s1 = 1 := by omega
      subst s1
      have hlt1' : y (ell2 S m) P 1 <
          y (ell2 S m) (DSplice.splice F' Y v b) 1 := by
        simpa only [Profile.y_one, Profile.lam2_one] using hQstrict
      exact (ne_of_lt hlt1') heq1

    obtain ⟨p1, hp1k, hp1P, hp1E, hp1dir, hp1after, hyR1⟩ :=
      SPrep.rec_line R hc.below hD2 (s := 1) le_rfl (show 1 ≤ tdep R by omega)
    obtain ⟨p1', hp1'k, hp1'P, hp1'E, hp1'dir, hp1'after, hyR'1⟩ :=
      SPrep.rec_line R' hc.below hD2' (s := 1) le_rfl (show 1 ≤ tdep R' by omega)
    have hp1Px : VisibleGlueOn P (ell2 S m) p1 := by
      simpa only [Profile.lam2_one] using hp1P
    have hp1'Ex : VisibleGlueOn (Epre R') (ell2 S m) p1' := by
      simpa only [Profile.lam2_one] using hp1'E
    have hp1p : p1 < p := hpafter p1 hp1Px hs12
    have hp1Y := common_visibleGlueOn hc le_rfl (by omega) hp1k hp1P hyR1

    have hyQ1On : yOn (DSplice.splice F' Y v b) (ell2 S m) =
        ((mid2 P p1 1 : ℤ) : WithTop ℤ) := by
      calc
        yOn (DSplice.splice F' Y v b) (ell2 S m) =
            y (ell2 S m) (DSplice.splice F' Y v b) 1 :=
          (Profile.y_one (ell2 S m) (DSplice.splice F' Y v b)).symm
        _ = y (ell2 S m) P 1 := heq1.symm
        _ = ((mid2 P p1 1 : ℤ) : WithTop ℤ) := hyR1
    have hneTop : yOn (DSplice.splice F' Y v b) (ell2 S m) ≠ ⊤ := by
      rw [hyQ1On]
      exact WithTop.coe_ne_top
    obtain ⟨q, hq⟩ := (Profile.yOn_ne_top_iff).1 hneTop
    have hqheight : mid2 (DSplice.splice F' Y v b) q 1 = mid2 P p1 1 := by
      exact WithTop.coe_eq_coe.mp
        ((Profile.yOn_eq hq).symm.trans hyQ1On)

    /- A lowest `l`-glue of the splice cannot be the seam or a suffix glue: all suffix
    indices are after `p1` in `Y` and are therefore strictly higher. -/
    have hqv : q < v := by
      by_contra h
      have hvq : v ≤ q := by omega
      have hlenQ := DSplice.length_splice F' Y v b hv
      have hqg := hq.1
      change q + 1 < (DSplice.splice F' Y v b).length at hqg
      have hYlen : b + (q - v) + 1 < Y.length := by omega
      have hm := DSplice.mid2_splice_ge F' Y v b q hv hpos.symm hvq
      have hlineY : mid2 Y (b + (q - v)) 0 = ell2 S m := by
        calc
          mid2 Y (b + (q - v)) 0 =
              mid2 (DSplice.splice F' Y v b) q 0 := (congrFun hm 0).symm
          _ = ell2 S m := hq.2.1
      have hltY := SPrep.lowest_lt hc.live.1.1.1 hp1Y hYlen (by rw [Profile.lam2_one]; exact hlineY) (by omega)
      have hmidp1 := common_mid2 hc hp1k
      have hltQ : mid2 P p1 1 < mid2 (DSplice.splice F' Y v b) q 1 := by
        calc
          mid2 P p1 1 = mid2 Y p1 1 := (congrFun hmidp1 1).symm
          _ < mid2 Y (b + (q - v)) 1 := hltY
          _ = mid2 (DSplice.splice F' Y v b) q 1 := (congrFun hm 1).symm
      omega

    have hprof1 := hbefore 1 le_rfl (by omega)
    have hheightEq : mid2 P' p1' 1 = mid2 P p1 1 := by
      rw [hyR'1, hyR1] at hprof1
      exact WithTop.coe_eq_coe.mp hprof1
    have hqF : q + 1 < F'.length := by omega
    have hqE : q + 1 < (Epre R').length := by omega
    have hmQF := DSplice.mid2_splice_lt F' Y v b q hv hqv
    have hmEF := mid2_eq_of_prefix he.pre hqF
    have hqE0 : mid2 (Epre R') q 0 = ell2 S m := by
      calc
        mid2 (Epre R') q 0 = mid2 F' q 0 := congrFun hmEF 0
        _ = mid2 (DSplice.splice F' Y v b) q 0 := (congrFun hmQF 0).symm
        _ = ell2 S m := hq.2.1
    have hqE1 : mid2 (Epre R') q 1 = mid2 P' p1' 1 := by
      calc
        mid2 (Epre R') q 1 = mid2 F' q 1 := congrFun hmEF 1
        _ = mid2 (DSplice.splice F' Y v b) q 1 := (congrFun hmQF 1).symm
        _ = mid2 P p1 1 := hqheight
        _ = mid2 P' p1' 1 := hheightEq.symm
    have hp1'mid := rec_mid2_le_cut R' hD2' hp1'k
    have hqE1' : mid2 (Epre R') q 1 = mid2 (Epre R') p1' 1 :=
      hqE1.trans (congrFun hp1'mid 1).symm
    have hqeq : q = p1' :=
      SPrep.glue_eq (SPrep.rec_path R') hqE hp1'Ex.1
        (hqE0.trans hp1'Ex.2.1.symm) hqE1'
    subst q

    have hQps0 : ps (DSplice.splice F' Y v b) p1' = ps P' p1' := by
      calc
        ps (DSplice.splice F' Y v b) p1' = ps F' p1' :=
          DLastContact.ps_splice_le F' Y v b p1' hv (by omega)
        _ = ps (Epre R') p1' := (ps_eq_of_prefix he.pre (by omega)).symm
        _ = ps P' p1' := rec_ps_le_succ R' hD2' (by omega)
    have hQps1 : ps (DSplice.splice F' Y v b) (p1' + 1) = ps P' (p1' + 1) := by
      calc
        ps (DSplice.splice F' Y v b) (p1' + 1) = ps F' (p1' + 1) :=
          DLastContact.ps_splice_le F' Y v b (p1' + 1) hv (by omega)
        _ = ps (Epre R') (p1' + 1) := (ps_eq_of_prefix he.pre (by omega)).symm
        _ = ps P' (p1' + 1) := rec_ps_le_succ R' hD2' (by omega)
    have hdirQ : OutputDir (DSplice.splice F' Y v b) p1' R'.s.dir := by
      refine ⟨hq.1, ?_⟩
      rw [hQps1, hQps0]
      exact hp1'dir.2
    have hepsQ' : eps (ell2 S m) (DSplice.splice F' Y v b) = R'.s :=
      SPrep.eps_eq_of hQpath hq hdirQ
    have hepsQ : eps (ell2 S m) (DSplice.splice F' Y v b) = R.s :=
      hepsQ'.trans (hsign hs12)
    have hepsQP : eps (ell2 S m) (DSplice.splice F' Y v b) = eps (ell2 S m) P :=
      hepsQ.trans (SPrep.rec_eps R).symm

    /- Now the profile lines of `Q` and `P` are literally the same. -/
    have hprofLe : ∀ s, 1 ≤ s → s ≤ s1 →
        y (ell2 S m) P s ≤ y (ell2 S m) (DSplice.splice F' Y v b) s := by
      intro s hs hss
      have h := hQlower s hs hss
      simpa only [Profile.y, SPrep.rec_eps R, hepsQ] using h
    have hprofStrict : y (ell2 S m) P s1 <
        y (ell2 S m) (DSplice.splice F' Y v b) s1 := by
      simpa only [Profile.y, SPrep.rec_eps R, hepsQ] using hQstrict

    /- Choose the first strict profile coordinate.  Weak monotonicity makes every
    preceding coordinate equal. -/
    have hex : ∃ r : ℕ, 1 ≤ r ∧ r ≤ s1 ∧
        y (ell2 S m) P r < y (ell2 S m) (DSplice.splice F' Y v b) r :=
      ⟨s1, hs1, le_rfl, hprofStrict⟩
    obtain ⟨r, hrdef⟩ : ∃ r, r = Nat.find hex := ⟨_, rfl⟩
    have hr := Nat.find_spec hex
    rw [← hrdef] at hr
    have hmin : ∀ s, s < r →
        ¬ (1 ≤ s ∧ s ≤ s1 ∧
          y (ell2 S m) P s < y (ell2 S m) (DSplice.splice F' Y v b) s) := by
      intro s hsr
      rw [hrdef] at hsr
      exact Nat.find_min hex hsr
    have heqBefore : ∀ s, 1 ≤ s → s < r →
        y (ell2 S m) (DSplice.splice F' Y v b) s = y (ell2 S m) P s := by
      intro s hs hsr
      have hss : s ≤ s1 := by omega
      have hle := hprofLe s hs hss
      have hrev : y (ell2 S m) (DSplice.splice F' Y v b) s ≤
          y (ell2 S m) P s := by
        apply not_lt.mp
        intro hlt
        exact hmin s hsr ⟨hs, hss, hlt⟩
      exact le_antisymm hrev hle
    have hkey := SKey.keyBefore_of_profile
      (x2 := ell2 S m) (P := P) (L := L) (Q := DSplice.splice F' Y v b)
      hc.tw hc.inclass (r := r) hr.1 (by omega) heqBefore
      (fun _ => hepsQP) hr.2.2
    exact SKey.not_live hc.first hQlive hkey

end MW17.LemmaS

end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.CombStmt
import Lemmas.SOrient
import Lemmas.SSetup
import Lemmas.SCase1
import Lemmas.SCase2
-/
/- Source Lemmas.LemmaS; source SHA256 35e13b2e2bc529c20120d3ba4550b9b0f864c8e4655a9dd953f762da8b6479f8 -/
section
set_option autoImplicit false


/-!
# Lemma S (F16)

Assembly of Lemma S from its four pieces (orientation entry, line setup, line case 1, line case 2).
-/

namespace MW17.LemmaS

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry MW17 MW17.Profile

theorem lemma_S {Label : Type*} [DecidableEq Label] (S : System 2 Label) (m : ℕ+) :
    MW17.Comb.StmtS S m := by
  intro α w tie L P R Y P' R' F' hc he hentry
  rcases hentry with ho | ⟨s1, hl⟩
  · exact orient_case hc he ho
  · rcases line_setup hc he hl with hd | hd
    · exact line_case2 hc he hl hd
    · exact line_case1 hc hd

end MW17.LemmaS

end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.GrowsProduced
import Lemmas.SPrep
import Lemmas.SKey
import Lemmas.SStmt
import Lemmas.TypedToList
-/
/- Source Lemmas.ReplayOk; source SHA256 41efb22d71b0f9064dee3776f62d7780cf031512652a33139da16d5d60ced2e6 -/
section
set_option autoImplicit false


/-!
# Replay over a low produced assembly

Status: UNCOMPILED (Lean 4.30.0 / Mathlib c5ea00351c28e24afc9f0f84379aa41082b1188f).
-/

namespace MW17.LemmaTN

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry
open MW17 MW17.Profile MW17.LemmaS

variable {Label : Type*} [DecidableEq Label]

/-- `Profile.replayed` and PATH3's `compatiblePrefix` perform the same scan.
The former writes agreement as `none ∨ some a.2`; the latter writes it as
`TypedWord.AgreesWith`. -/
private theorem replayed_eq_compatiblePrefix
    (α : RawAssembly 2 (GluePort Label)) (E : List (PTile Label)) :
    replayed α E = compatiblePrefix α E := by
  classical
  unfold replayed compatiblePrefix
  apply congrArg (fun p : PTile Label → Bool => E.takeWhile p)
  funext a
  cases h : α a.1 with
  | none =>
      simp [TypedWord.AgreesWith, h]
  | some t =>
      by_cases ht : t = a.2
      · subst t
        simp [TypedWord.AgreesWith, h]
      · simp [TypedWord.AgreesWith, h, ht]

/-- REPLAY: replaying a low grown path over a low producible state produces
exactly `replayAsm`, and the resulting state remains low. -/
theorem replay_ok {S : System 2 Label} (htemp : S.TemperatureOne) {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    {α : S.State} (hα : S.Producible α)
    (hlow : ∀ p ∈ α.1.support, p 1 < hHeight m)
    {E : List (PTile Label)} (hE : GrowsFrom S S.seedState E)
    (hElow : NowhereHSuccessful m E) :
    ∃ β : S.State, S.Producible β ∧ β.1 = replayAsm α.1 E ∧
      ∀ p ∈ β.1.support, p 1 < hHeight m := by
  classical
  have hα' : S.Produces S.seedState α := hα

  -- The seed anchor of `E` is still present in every produced extension `α`.
  obtain ⟨parent, hanch⟩ :=
    GrowsProduced.anchored_of_growsFrom hE
  have hseedα :
      Configuration.IsSubconfiguration S.seedState.1 α.1 :=
    System.Produces.isSubconfiguration S hα'
  have hparentα : α.1 parent.1 = some parent.2 :=
    hseedα parent.1 parent.2 hanch.parent_occupied

  -- PATH3 performs the scan, skipping agreeing occupied cells and attaching
  -- exactly the vacant cells, and identifies the final raw assembly as the
  -- compatible left-biased union.
  rcases compatiblePrefix_replay S htemp α parent
      (GrowsProduced.toTypedPath S E hE.1 hE.2.1)
      hparentα hanch.parent_step hanch.inventory with
    ⟨_, _, _, _, β, _, hfin, hjoin, _, _, _⟩
  rcases hjoin with ⟨hc, hβjoin⟩

  have hβprod : S.Producible β :=
    System.Produces.trans S hα' (hfin.toProduces S)

  have hrep : compatiblePrefix α.1 E = replayed α.1 E :=
    (replayed_eq_compatiblePrefix α.1 E).symm
  have hβraw : β.1 = replayAsm α.1 E := by
    calc
      β.1 =
          Configuration.join α.1
            (TypedWord.asm (compatiblePrefix α.1 E)) hc := hβjoin
      _ = replayAsm α.1 E := by
        funext p
        rcases hh : α.1 p with _ | x <;>
          simp only [Configuration.join, replayAsm, hh, hrep]

  have hEbelow : ∀ i, i < E.length → ps E i 1 < hHeight m :=
    SPrep.grows_low hbelow hE hElow

  refine ⟨β, hβprod, hβraw, ?_⟩
  intro p hp
  change β.1 p ≠ none at hp
  rw [hβraw] at hp
  cases hαp : α.1 p with
  | none =>
      -- A new occupied cell is supplied by the replayed prefix.  Read its
      -- node back from `asm`, move it through the prefix inclusion into `E`,
      -- and use the height bound on the grown path.
      have hasm : TypedWord.asm (replayed α.1 E) p ≠ none := by
        simpa [replayAsm, hαp] using hp
      cases hval : TypedWord.asm (replayed α.1 E) p with
      | none =>
          exact (hasm hval).elim
      | some t =>
          have hmemF : (p, t) ∈ replayed α.1 E :=
            TypedWord.mem_of_asm_eq_some hval
          have hmemE : (p, t) ∈ E :=
            (replayed_prefix α.1 E).subset hmemF
          rw [List.mem_iff_getElem] at hmemE
          rcases hmemE with ⟨i, hi, hit⟩
          have hpos : ps E i = p := by
            unfold ps
            rw [GrowsProduced.tl_eq_getElem E hi, hit]
          rw [← hpos]
          exact hEbelow i hi
  | some t =>
      -- An old occupied cell is unchanged by the left-biased replay union.
      apply hlow p
      change α.1 p ≠ none
      simp [hαp]

end MW17.LemmaTN

end

open Tile Tile.ATAM Tile.Geometry Tile.Blocks MW17

theorem stage3_checked_body.{v} : MW17.P2MStage1Draft.node_T.{v} →
    MW17.P2MStage1Draft.node_combination.{v} := by
  intro hT Label inst S htemp m hbelow hfin hrec
  have hrecNative : ∀ P, HSuccessful S m P → Nonempty (MW17.Record S m P) := by
    intro P hP
    exact (MW17.P2MStage2Adapters.recordFields_iff_nonemptyRecord S m P).mp (hrec P hP)
  exact MW17.Comb.combination_of_lemmas S htemp m hbelow hfin hrecNative
    (fun ht hb {α} hα hlow {E} hE hElow =>
      MW17.LemmaTN.replay_ok (m := m) ht hb hα hlow hE hElow)
    (fun hb {P} R {X} hX hpre hsucc hvis hl => by
      rcases R with ⟨s, k, D, vis, encl, low, same, turn, cut, full, clear⟩
      cases s with
      | plus => exact hT hb .plus k D ⟨vis, encl, low, same, turn, cut, full, clear⟩ hX hpre hsucc hvis hl
      | minus => exact hT hb .minus k D ⟨vis, encl, low, same, turn, cut, full, clear⟩ hX hpre hsucc hvis hl)
    (fun hb {α w tie L P} R hfirst hP htw hLP hF {X} hX hXP =>
      MW17.LemmaTN.lemma_N R hb hfirst hP htw hLP hF hX hXP)
    (MW17.LemmaS.lemma_S S m)

theorem solution.{v} : MW17.P2MStage1Draft.node_combination.{v} :=
  stage3_checked_body.{v} (@MW17.stage2_T.{v})
