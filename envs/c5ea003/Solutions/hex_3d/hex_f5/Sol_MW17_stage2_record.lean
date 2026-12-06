-- Prove2me | solution 1 for MW17.stage2_record
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-13T13:25:04.831468+00:00
-- url     : https://prove2.me/submissions/ddaaf054-725d-4ca7-a6ce-ac199fc783ae

import Theorems.hex_f5.hex_4d.Thm_MW17_stage2_A
import Theorems.hex_b2.hex_c8.Thm_MW17_stage2_fullvis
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
import Mathlib.Computability.TuringMachine.PostTuringMachine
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
import Definitions.hex_5c.hex_17.Def_Tile_ATAM_FiniteRun_r3
import Definitions.hex_d7.hex_6e.Def_Tile_ATAM_Ancestry_r3
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Pigeonhole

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
open MW17

/-! ## Lattice neighbours -/

/-- Two tile positions are lattice neighbours. -/
def Nbr (p q : MW17.Pos) : Prop := UnitStep (Point.ofPosition p) (Point.ofPosition q)

theorem nbr_iff (p q : MW17.Pos) : Nbr p q ↔
    (q 0 = p 0 + 1 ∧ q 1 = p 1) ∨ (q 0 = p 0 - 1 ∧ q 1 = p 1) ∨
      (q 0 = p 0 ∧ q 1 = p 1 + 1) ∨ (q 0 = p 0 ∧ q 1 = p 1 - 1) := by
  simp [Nbr, UnitStep, Point.ofPosition]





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











/-! ## Segments -/

/-- A finite point sequence `f 0, …, f (n - 1)`. -/
structure Seg where
  n : ℕ
  f : ℕ → Point

namespace Seg











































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




















/-! ## Arcs of cell sequences -/































/-! ## Side constancy along runs and parity facts -/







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

theorem nodup (P : TypedPath d law) : (P.nodes.map Prod.fst).Nodup := P.simple.1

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



/-- The core replay input `PositiveLabeledPath law parent tail` is exactly the chain
condition on `parent :: tail`. -/
theorem positiveLabeledPath_iff_isChain (law : Model.InteractionLaw PortState)
    (parent : Node d PortState) (tail : TypedWord d PortState) :
    PositiveLabeledPath law parent tail ↔
      (parent :: tail).IsChain (PositiveRouteStep law) := by
  induction tail generalizing parent with
  | nil =>
      exact ⟨fun _ => List.isChain_singleton parent, fun _ => .nil parent⟩
  | cons child rest ih =>
      rw [List.isChain_cons_cons, ← ih]
      constructor
      · intro h
        cases h with
        | cons hstep hrest => exact ⟨hstep, hrest⟩
      · rintro ⟨hstep, hrest⟩
        exact .cons hstep hrest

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

/-- **PATH2 (finite).** At temperature one, a path anchored at a legal state `α` is
realised by an exact chronological `PlacementRun` from `α` whose placement list is the
node list of `P`.  The final state `β` satisfies `β = α ∪ asm P`: each node is placed with
its tile and every cell off `P` is unchanged. -/
theorem anchored_placementRun (S : System d Label) (htemperature : S.TemperatureOne)
    {α : S.State} {parent : Node d (GluePort Label)}
    {P : TypedPath d S.glue.interactionLaw} (h : Anchored S α parent P) :
    ∃ β : S.State,
      S.PlacementRun α (P.nodes.map (System.placementOfNode S)) β ∧
        S.FiniteProduces α β ∧
          (∀ n ∈ P.nodes, β.1 n.1 = some n.2) ∧
            ∀ p, p ∉ P.nodes.map Prod.fst → β.1 p = α.1 p := by
  have hchain : PositiveLabeledPath S.glue.interactionLaw parent P.nodes := by
    rw [positiveLabeledPath_iff_isChain, List.isChain_cons]
    refine ⟨?_, P.chain⟩
    intro y hy
    rw [List.head?_eq_head P.ne_nil, Option.mem_some_iff] at hy
    subst y
    exact h.parent_step
  rcases System.placementRunPositivePath S htemperature α parent P.nodes
      h.parent_occupied hchain P.nodup h.inventory h.vacant with
    ⟨β, hrun, hplaced, hoff⟩
  exact ⟨β, hrun, hrun.toFiniteProduces S, hplaced, hoff⟩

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
open MW17 MW17.Curve MW17.Curve.Seg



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











end List

/-! ## KEY between `l` and the line of glue `k`; Claim U on the profile

`key_order`, `key_between`: KEY^ε (`MW17.RepKey.after_visible`) for a path whose last tile is
strictly highest: glue `k` comes after `g_l` and points the same way, and on every odd line `X`
strictly between, `P` has a lowest glue, with index in `(p1, k)`.  `claimU_yOn`: Claim U in the
profile form, `yOn E X = yOn P X` for every odd `X` from `l` to the line of glue `k`. -/

section Profile

variable {Label : Type*} [DecidableEq Label]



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























end Profile

end MW17.ClaimU

end

/- Original source header (imports hoisted; attribution retained):
import Definitions.Def_MW17_shape
-/
/- Source Lemmas.ShapeFacts; source SHA256 c5e6b8291015715a62f8e46897870ebf9a9c556cf34e4fcd4686d3f56f4959b5 -/
section
set_option autoImplicit false


/-!
# `MW17.ShapeFacts`: access lemma

`MW17.ShapeFacts S N m` (frozen, `Definitions/Def_MW17_shape.lean`; the interface renamed from `ShapeFacts` of
ASSIGN-613-9) packages exactly the three consequences of the simulation hypothesis that the Theorem 6.1 chain
consumes (zone Z, seed cage, terminal block T); see `notes/SHAPEHYP-613.md` for the consumer of each field.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

theorem ShapeFacts.zone_mem {Label : Type*} [DecidableEq Label]
    {S : Tile.ATAM.System 2 Label} {N : ℕ} {m : ℕ+} (h : ShapeFacts S N m)
    (a : S.State) (ha : S.Producible a) (p : Pos) (hp : p ∈ a.1.support) :
    p ∈ simulationZone m N :=
  h.zone a ha hp

/-- The seed cage in the `scaleInt` form used by the chain. -/
theorem ShapeFacts.cage {Label : Type*} [DecidableEq Label]
    {S : Tile.ATAM.System 2 Label} {N : ℕ} {m : ℕ+} (h : ShapeFacts S N m)
    (p : Pos) (hp : p ∈ S.seed.support) :
    -scaleInt m ≤ p 0 ∧ p 0 < 2 * scaleInt m ∧ -scaleInt m ≤ p 1 ∧ p 1 < 2 * scaleInt m :=
  h.seedCage p hp

end MW17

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

/-- **F7.** At temperature one, a path growing from a legal state `α` is attached to `α`
tile by tile: the result is finitely produced from `α`, holds every tile of the path, and
agrees with `α` off the cells of the path. -/
theorem growsFrom_finiteProduces (S : System 2 Label) (htemp : S.TemperatureOne)
    {α : S.State} {P : List (PTile Label)} (hP : GrowsFrom S α P) :
    ∃ β : S.State, S.FiniteProduces α β ∧ (∀ a ∈ P, β.1 a.1 = some a.2) ∧
      ∀ p, p ∉ P.map Prod.fst → β.1 p = α.1 p := by
  obtain ⟨parent, h⟩ := anchored_of_growsFrom hP
  obtain ⟨β, -, hfin, hplaced, hoff⟩ := anchored_placementRun S htemp h
  exact ⟨β, hfin, hplaced, hoff⟩



/-- **F7, seed form** (ANSWER-d6 §10 item 7): a path growing from the seed lies in a
producible state. -/
theorem growsFrom_seed_producible (S : System 2 Label) (htemp : S.TemperatureOne)
    {P : List (PTile Label)} (hP : GrowsFrom S S.seedState P) :
    ∃ β : S.State, S.Producible β ∧ ∀ a ∈ P, β.1 a.1 = some a.2 := by
  obtain ⟨β, hfin, hplaced, -⟩ := growsFrom_finiteProduces S htemp hP
  exact ⟨β, hfin.toProduces S, hplaced⟩

end MW17.GrowsProduced

end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.ShapeFacts
import Lemmas.F12Search
import lemmas.RepLemma58
import Lemmas.ClaimU
import Lemmas.GrowsProduced
import lemmas.Z3Zone
import lemmas.WholeSeedCage
-/
/- Source Lemmas.F13Records; source SHA256 c26fcbb1eff8cf98cd467d08f9f7c2a554be22e269fecdc04fa5dfe921b78ff1 -/
section
set_option autoImplicit false


/-!
# F13: records for h-successful paths

Status: UNCOMPILED (Lean 4.30.0 / Mathlib
c5ea00351c28e24afc9f0f84379aa41082b1188f).

The proof first produces a visible horizontal glue on `ell`, applies the
windowed Lemma 5.8 and the repaired Lemma 5.10 search, eliminates the OUTSIDE
alternative using the simulation-zone theorem, and packages the resulting
branch as a `Record`.
-/

namespace MW17.F13

open Tile Tile.ATAM Tile.Blocks MW17
open Tile.Geometry
open MW17.Curve

universe u v

variable {Label : Type v} [DecidableEq Label]

private theorem tl_mem {P : List (PTile Label)} {i : ℕ}
    (hi : i < P.length) : tl P i ∈ P := by
  have h := List.getElem_mem hi
  simpa [tl, hi] using h

/-- Every tile of a path growing from the seed belongs to a producible
assembly and therefore lies in the simulation zone. -/
private theorem grown_tile_in_zone
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {Q : List (PTile Label)} (hQ : GrowsFrom S S.seedState Q)
    {a : PTile Label} (ha : a ∈ Q) :
    a.1 ∈ simulationZone m N := by
  obtain ⟨β, hβ, hplaced⟩ :=
    GrowsProduced.growsFrom_seed_producible S htemp hQ
  apply hEP.zone_mem β hβ a.1
  change β.1 a.1 ≠ none
  rw [hplaced a ha]
  simp

private theorem outside_is_impossible
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (h : ∃ Q : List (PTile Label), GrowsFrom S S.seedState Q ∧
      ∃ a ∈ Q, a.1 ∉ simulationZone m N) : False := by
  rcases h with ⟨Q, hQ, a, ha, hout⟩
  exact hout (grown_tile_in_zone S htemp N hN m hEP hQ ha)

/-- A lowest crossing on the odd doubled abscissa `ell2` is horizontal,
so its output direction is east or west. -/
private theorem visible_side_of_glue
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (hpath : IsPath S P) {g : ℕ}
    (hg : VisibleGlueOn P (ell2 S m) g) :
    ∃ s, VisibleOnEllIn S m P s := by
  let z : ℤ :=
    (S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 2 * (m : ℤ)
  have hell : ell2 S m = 2 * z + 3 := by
    rfl
  have hnbr :=
    (Curve.nbr_iff (ps P g) (ps P (g + 1))).1
      (Curve.nbr_of_isPath hpath hg.1)
  rcases hnbr with hE | hW | hN | hS
  · refine ⟨Side.plus, ?_⟩
    refine ⟨g, hg, ?_⟩
    refine ⟨hg.1, ?_⟩
    funext q
    fin_cases q <;>
      simp [Side.dir, east, Direction.step, AxisSign.coefficient,
        Position.translate] <;> omega
  · refine ⟨Side.minus, ?_⟩
    refine ⟨g, hg, ?_⟩
    refine ⟨hg.1, ?_⟩
    funext q
    fin_cases q <;>
      simp [Side.dir, west, Direction.step, AxisSign.coefficient,
        Position.translate] <;> omega
  · exfalso
    have hx := hg.2.1
    rw [hell] at hx
    unfold mid2 at hx
    simp only [Pi.add_apply] at hx
    omega
  · exfalso
    have hx := hg.2.1
    rw [hell] at hx
    unfold mid2 at hx
    simp only [Pi.add_apply] at hx
    omega

/-- An h-successful path crosses `ell`, and a lowest crossing has one of the
two horizontal polarities. -/
private theorem visible_side_exists
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (P : List (PTile Label)) (hP : HSuccessful S m P) :
    ∃ s, VisibleOnEllIn S m P s := by
  let c : ℤ :=
    (S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 2 * (m : ℤ) + 1
  have hmpos : 0 < (m : ℤ) := by
    have hm := scaleInt_pos m
    change 0 < (m : ℤ) at hm
    exact hm
  have hcard0 : 0 ≤ (S.tileSet.card : ℤ) := by
    positivity

  /- The first path tile is adjacent to a seed tile, whose x-coordinate is
  strictly below `2m`. -/
  obtain ⟨q, tq, hq, hinter⟩ := hP.1.2.2.2.1
  have hqseed : S.seed q ≠ none := by
    change S.seed q = some tq at hq
    rw [hq]
    simp
  have hcage :=
    hEP.cage q hqseed
  have hqx : q 0 < 2 * (m : ℤ) := by
    have hx := hcage.2.1
    change q 0 < 2 * (m : ℤ) at hx
    exact hx
  have hnbr0 : Curve.Nbr q (ps P 0) := by
    simpa [ps] using Curve.nbr_of_interacts hinter
  have hfirst0 : ps P 0 0 ≤ 2 * (m : ℤ) := by
    rcases (Curve.nbr_iff q (ps P 0)).1 hnbr0 with hE | hW | hN | hS <;>
      omega
  have hfactor0 : 0 ≤ 3 * (m : ℤ) + 1 := by omega
  have hprod0 :
      0 ≤ (S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) :=
    mul_nonneg hcard0 hfactor0
  have hfirst : ps P 0 0 ≤ c := by
    dsimp [c]
    omega

  /- The last path tile has height `10m`.  Since it lies in the simulation
  zone, it must be in the vertical arm C. -/
  have hlen : 0 < P.length := List.length_pos_of_ne_nil hP.1.2.1
  let last : ℕ := P.length - 1
  have hlast : last < P.length := by
    dsimp [last]
    omega
  have hlastEq : last + 1 = P.length := by
    dsimp [last]
    omega
  have hlastY : ps P last 1 = hHeight m :=
    (hP.2 last hlast).2 hlastEq
  have hlastY10 : ps P last 1 = 10 * (m : ℤ) := by
    simpa [hHeight] using hlastY
  have hlastZone : ps P last ∈ simulationZone m N := by
    have hz := grown_tile_in_zone S htemp N hN m hEP hP.1
      (tl_mem hlast)
    simpa [ps] using hz
  change
    ((0 ≤ ps P last 0 ∧
        ps P last 0 ≤ ((N : ℤ) + 2) * (m : ℤ) - 1 ∧
        -(m : ℤ) ≤ ps P last 1 ∧
        ps P last 1 ≤ 2 * (m : ℤ) - 1) ∨
      (-(m : ℤ) ≤ ps P last 0 ∧ ps P last 0 ≤ -1 ∧
        0 ≤ ps P last 1 ∧ ps P last 1 ≤ (m : ℤ) - 1) ∨
      ((N : ℤ) * (m : ℤ) ≤ ps P last 0 ∧
        ps P last 0 ≤ ((N : ℤ) + 3) * (m : ℤ) - 1 ∧
        0 ≤ ps P last 1)) at hlastZone
  have hNx : (N : ℤ) * (m : ℤ) ≤ ps P last 0 := by
    rcases hlastZone with hA | hB | hC
    · have hy := hA.2.2.2
      exfalso
      omega
    · have hy := hB.2.2.2
      exfalso
      omega
    · exact hC.1

  /- The numerical hypothesis on N places the vertical arm strictly to the
  right of c. -/
  have hN' :
      (20 : ℤ) * ((S.tileSet.card : ℤ) + 1) ≤ (N : ℤ) := by
    exact_mod_cast hN
  have hNm :
      (20 : ℤ) * ((S.tileSet.card : ℤ) + 1) * (m : ℤ) ≤
        (N : ℤ) * (m : ℤ) :=
    mul_le_mul_of_nonneg_right hN' (le_of_lt hmpos)
  have hgapFactor : 0 ≤ 17 * (m : ℤ) - 1 := by omega
  have hgap :
      0 ≤ (S.tileSet.card : ℤ) * (17 * (m : ℤ) - 1) :=
    mul_nonneg hcard0 hgapFactor
  have htail : 0 < 18 * (m : ℤ) - 1 := by omega
  have hsum :
      0 < (S.tileSet.card : ℤ) * (17 * (m : ℤ) - 1) +
        (18 * (m : ℤ) - 1) :=
    add_pos_of_nonneg_of_pos hgap htail
  have hdecomp :
      (20 : ℤ) * ((S.tileSet.card : ℤ) + 1) * (m : ℤ) - c =
        (S.tileSet.card : ℤ) * (17 * (m : ℤ) - 1) +
          (18 * (m : ℤ) - 1) := by
    dsimp [c]
    ring
  have hc20 :
      c < (20 : ℤ) * ((S.tileSet.card : ℤ) + 1) * (m : ℤ) := by
    have hdiff :
        0 < (20 : ℤ) * ((S.tileSet.card : ℤ) + 1) * (m : ℤ) - c := by
      rw [hdecomp]
      exact hsum
    exact sub_pos.mp hdiff
  have hcN : c < (N : ℤ) * (m : ℤ) := lt_of_lt_of_le hc20 hNm
  have hclast : c < ps P last 0 := lt_of_lt_of_le hcN hNx

  /- A unit-step path from the first tile to the last crosses the half-integer
  line c+1/2. -/
  obtain ⟨g0, hg0zero, hg0last, hg0mid⟩ :=
    ClaimU.cross_up (S := S) (P := P) hP.1.1 c
      0 hfirst last (Nat.zero_le last) hlast hclast
  have hg0len : g0 + 1 < P.length := by
    dsimp [last] at hg0last
    omega
  have hell : ell2 S m = 2 * c + 1 := by
    dsimp [c]
    unfold ell2
    ring
  have hg0ell : mid2 P g0 0 = ell2 S m := by
    rw [hell]
    exact hg0mid
  obtain ⟨g, hg⟩ :=
    ClaimU.exists_visibleGlueOn (P := P) hg0len hg0ell
  exact visible_side_of_glue hP.1.1 hg

/-- Every abscissa in the record's cut interval lies far enough to the right
of the source seed for `seedClearOf_of_ge` to apply. -/
private theorem interval_lower_bound
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    {s : Side} {k : ℕ} (hwin : InWindow S m P s k)
    (x2 : ℤ)
    (hx : match s with
      | .plus => ell2 S m ≤ x2 ∧ x2 ≤ mid2 P k 0
      | .minus => mid2 P k 0 ≤ x2 ∧ x2 ≤ ell2 S m) :
    4 * (m : ℤ) + 1 ≤ x2 := by
  have hmpos : 0 < (m : ℤ) := by
    have hm := scaleInt_pos m
    change 0 < (m : ℤ) at hm
    exact hm
  have hcard0 : 0 ≤ (S.tileSet.card : ℤ) := by
    positivity
  cases s with
  | plus =>
      change ell2 S m ≤ x2 ∧ x2 ≤ mid2 P k 0 at hx
      have hfactor0 : 0 ≤ 3 * (m : ℤ) + 1 := by omega
      have hprod0 :
          0 ≤ (S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) :=
        mul_nonneg hcard0 hfactor0
      have hell : 4 * (m : ℤ) + 1 ≤ ell2 S m := by
        unfold ell2
        nlinarith [hprod0]
      exact le_trans hell hx.1
  | minus =>
      change
        ell2 S m -
            2 * ((S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 1) ≤
              mid2 P k 0 ∧
          mid2 P k 0 < ell2 S m at hwin
      change mid2 P k 0 ≤ x2 ∧ x2 ≤ ell2 S m at hx
      calc
        4 * (m : ℤ) + 1 =
            ell2 S m -
              2 * ((S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 1) := by
                unfold ell2
                ring
        _ ≤ mid2 P k 0 := hwin.1
        _ ≤ x2 := hx.1



end MW17.F13

end

open Tile Tile.ATAM Tile.Geometry Tile.Blocks MW17

open MW17.F13

theorem stage3_checked_body.{v} : MW17.P2MStage1Draft.node_A.{0, v} →
    MW17.P2MStage1Draft.node_fullvis.{v} → MW17.P2MStage1Draft.node_record.{v} := by
  intro hA hFullvis Label inst S htemp N hN m hZ hC hTop
  have hEP : MW17.ShapeFacts S N m := ⟨hZ, hC, hTop⟩
  have hrec : ∀ P, HSuccessful S m P → Nonempty (MW17.Record S m P) := by
    intro P hP
    obtain ⟨s, hvis⟩ := visible_side_exists S htemp N hN m hEP P hP
    obtain ⟨i, j, hpair, hwinI, hwinJ⟩ :=
      (hA.2.2 S htemp N hN m hZ hC hTop).2.1 P hP s hvis
    rcases hFullvis S htemp N hN m hZ hC hTop P hP s hvis i j hpair with
      hout | hbranch
    · exact (outside_is_impossible S htemp N hN m hEP hout).elim
    · rcases hbranch with
        ⟨k, hk, D, hencl, hlow, hsame, hturn, hfull⟩
      have hvside : VSide P s k := by
        rcases hk with rfl | rfl
        · exact hpair.2.2.2.2.1
        · exact hpair.2.2.2.2.2.1
      have hwinK : InWindow S m P s k := by
        rcases hk with rfl | rfl
        · exact hwinI
        · exact hwinJ
      cases s with
      | plus =>
        refine ⟨{ s := .plus
                  k := k
                  D := D
                  vis := hvis
                  encl := hencl
                  low := hlow
                  same := hsame
                  turn := hturn
                  cut := ⟨hvside, hwinK.1⟩
                  full := hfull
                  clear := fun x2 hx => (hA.2.2 S htemp N hN m hZ hC hTop).2.2 x2
                    (interval_lower_bound hwinK x2 hx) }⟩
      | minus =>
        refine ⟨{ s := .minus
                  k := k
                  D := D
                  vis := hvis
                  encl := hencl
                  low := hlow
                  same := hsame
                  turn := hturn
                  cut := ⟨hvside, hwinK.2⟩
                  full := hfull
                  clear := fun x2 hx => (hA.2.2 S htemp N hN m hZ hC hTop).2.2 x2
                    (interval_lower_bound hwinK x2 hx) }⟩
  intro P hP
  exact (MW17.P2MStage2Adapters.recordFields_iff_nonemptyRecord S m P).mpr (hrec P hP)

theorem solution.{v} : MW17.P2MStage1Draft.node_record.{v} :=
  stage3_checked_body.{v} (@MW17.stage2_A.{0, v}) (@MW17.stage2_fullvis.{v})
