-- Prove2me | solution 1 for MW17.stage2_A
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-13T08:37:46.504197+00:00
-- url     : https://prove2.me/submissions/e2cbd5dc-1b8b-4ce8-9cad-81f7e04aa75d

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
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Definitions.hex_e4.hex_ed.Def_Tile_ATAM_Replay_r3
import Definitions.hex_ce.hex_9b.Def_Tile_ATAM_SingletonRoot_r3
import Definitions.hex_5d.hex_07.Def_Tile_ATAM_Transitivity_r3
import Definitions.hex_5c.hex_17.Def_Tile_ATAM_FiniteRun_r3
import Definitions.hex_d7.hex_6e.Def_Tile_ATAM_Ancestry_r3
import Mathlib.Tactic.Linarith
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Defs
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

variable (N : ℕ)

/-! ## The cells of the flipped L in growth order -/

/-- The `n`-th cell of the flipped L: `(n, 0)` for `n ≤ N + 1`, `(N + 1, n - (N + 1))` above. -/
def lpos (n : ℕ) : Pos :=
  if n ≤ N + 1 then ![(n : ℤ), 0] else ![(N : ℤ) + 1, (n : ℤ) - ((N : ℤ) + 1)]

/-- The tile of `T_N` at the `n`-th cell. -/
def lval (n : ℕ) : TileType 2 (GluePort (Label.{u} N)) :=
  if n = 0 then seedTile N else if n ≤ N then armTile N (n - 1)
  else if n = N + 1 then cornerTile N else columnTile N

theorem lpos_coords (n : ℕ) :
    (n ≤ N + 1 ∧ lpos N n 0 = n ∧ lpos N n 1 = 0) ∨
      (N + 1 < n ∧ lpos N n 0 = (N : ℤ) + 1 ∧ lpos N n 1 = (n : ℤ) - ((N : ℤ) + 1)) := by
  unfold lpos
  by_cases h : n ≤ N + 1
  · left
    simp [h]
  · right
    simp [h]
    omega

theorem eq_lpos_of {p : Pos} {i : ℕ}
    (h : (i ≤ N + 1 ∧ p 0 = i ∧ p 1 = 0) ∨
      (N + 1 < i ∧ p 0 = (N : ℤ) + 1 ∧ p 1 = (i : ℤ) - ((N : ℤ) + 1))) :
    p = lpos N i := by
  rcases lpos_coords N i with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    rcases h with ⟨d, e, f⟩ | ⟨d, e, f⟩
  · exact pos_ext (by rw [b, e]) (by rw [c, f])
  · omega
  · omega
  · exact pos_ext (by rw [b, e]) (by rw [c, f])

theorem lpos_of_le {n : ℕ} (h : n ≤ N + 1) : lpos N n = ![(n : ℤ), 0] := by
  simp [lpos, h]

theorem lpos_zero : lpos N 0 = Position.origin := by
  rw [lpos_of_le N (Nat.zero_le _)]
  apply pos_ext <;> simp

theorem lpos_injective : Function.Injective (lpos N) := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  rcases lpos_coords N a with ⟨x, y, z⟩ | ⟨x, y, z⟩ <;>
    rcases lpos_coords N b with ⟨x', y', z'⟩ | ⟨x', y', z'⟩ <;> omega

/-! ## Glues -/

theorem glue_eq_of_lt {a b : ℕ} (ha : a < N + 2) (hb : b < N + 2)
    (h : glue.{u} N a = glue.{u} N b) : a = b := by
  have h' := congrArg (fun x => x.down.val) h
  simp only [glue, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  exact h'



/-! ## The one-step glue analysis -/

/-- A tile of `T_N` that binds through side `e` to the `n`-th cell of `L` sits at the backward
neighbour (an earlier cell) or at the forward neighbour `lpos N (n + 1)` with tile
`lval N (n + 1)`. -/
theorem step_key {p : Pos} {e : Direction 2} {n : ℕ}
    {tile : TileType 2 (GluePort (Label.{u} N))} {g : Label.{u} N}
    (htile : tile ∈ tileSet.{u} N)
    (hpos : Position.translate e.step p = lpos N n)
    (hnb : lval.{u} N n e.opposite = some g)
    (hte : tile e = some g) :
    (p = lpos N (n + 1) ∧ tile = lval.{u} N (n + 1)) ∨ ∃ i, i < n ∧ p = lpos N i := by
  have hx := congrFun hpos 0
  have hy := congrFun hpos 1
  simp only [Position.translate_apply] at hx hy
  simp only [tileSet, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at htile
  rcases dir_cases e with rfl | rfl | rfl | rfl
  · -- the neighbour is to the east: it is the backward neighbour
    simp only [east_opposite, east_step_zero, east_step_one] at hnb hx hy
    have hn : 1 ≤ n ∧ n ≤ N + 1 := by
      unfold lval at hnb
      split_ifs at hnb <;>
        simp only [seedTile, armTile, cornerTile, columnTile, mkTile_west,
          reduceCtorEq] at hnb <;> omega
    right
    refine ⟨n - 1, by omega, eq_lpos_of N ?_⟩
    rcases lpos_coords N n with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> omega
  · -- the neighbour is to the west: it is the backward neighbour of a forward tile
    simp only [west_opposite, west_step_zero, west_step_one] at hnb hx hy
    have hn : n ≤ N ∧ g = glue.{u} N n := by
      unfold lval at hnb
      split_ifs at hnb with h0 h1 h2
      · subst h0
        simp only [seedTile, mkTile_east, Option.some.injEq] at hnb
        exact ⟨Nat.zero_le _, hnb.symm⟩
      · simp only [armTile, mkTile_east, Option.some.injEq] at hnb
        refine ⟨h1, ?_⟩
        rw [← hnb]
        congr 1
        omega
      · simp [cornerTile] at hnb
      · simp [columnTile] at hnb
    obtain ⟨hnN, rfl⟩ := hn
    have hp : p = lpos N (n + 1) := by
      refine eq_lpos_of N (Or.inl ⟨by omega, ?_, ?_⟩)
      · rcases lpos_coords N n with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> push_cast <;> omega
      · rcases lpos_coords N n with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> omega
    left
    refine ⟨hp, ?_⟩
    rcases htile with rfl | rfl | rfl | ⟨k, hk, rfl⟩
    · simp [seedTile] at hte
    · simp only [cornerTile, mkTile_west, Option.some.injEq] at hte
      have := glue_eq_of_lt N (by omega) (by omega) hte
      subst this
      simp [lval]
    · simp [columnTile] at hte
    · simp only [armTile, mkTile_west, Option.some.injEq] at hte
      have := glue_eq_of_lt N (by omega) (by omega) hte
      subst this
      have h2 : k + 1 ≤ N := by omega
      simp [lval, h2]
  · -- the neighbour is to the north: it is the backward neighbour
    simp only [north_opposite, north_step_zero, north_step_one] at hnb hx hy
    have hn : N + 2 ≤ n := by
      unfold lval at hnb
      split_ifs at hnb <;>
        first
          | omega
          | simp only [seedTile, armTile, cornerTile, mkTile_south,
              reduceCtorEq] at hnb
    right
    refine ⟨n - 1, by omega, eq_lpos_of N ?_⟩
    rcases lpos_coords N n with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · omega
    · by_cases hn' : n - 1 ≤ N + 1
      · left
        refine ⟨hn', ?_, ?_⟩ <;> omega
      · right
        refine ⟨by omega, ?_, ?_⟩ <;> omega
  · -- the neighbour is to the south: a column tile on top
    simp only [south_opposite, south_step_zero, south_step_one] at hnb hx hy
    have hn : N + 1 ≤ n ∧ g = glue.{u} N (N + 1) := by
      unfold lval at hnb
      split_ifs at hnb with h0 h1 h2
      · simp [seedTile] at hnb
      · simp [armTile] at hnb
      · simp only [cornerTile, mkTile_north, Option.some.injEq] at hnb
        exact ⟨by omega, hnb.symm⟩
      · simp only [columnTile, mkTile_north, Option.some.injEq] at hnb
        exact ⟨by omega, hnb.symm⟩
    obtain ⟨hnN, rfl⟩ := hn
    have hp : p = lpos N (n + 1) := by
      refine eq_lpos_of N (Or.inr ⟨by omega, ?_, ?_⟩)
      · rcases lpos_coords N n with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> omega
      · rcases lpos_coords N n with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> push_cast <;> omega
    left
    refine ⟨hp, ?_⟩
    rcases htile with rfl | rfl | rfl | ⟨k, hk, rfl⟩
    · simp [seedTile] at hte
    · simp [cornerTile] at hte
    · have h2 : ¬ n + 1 ≤ N := by omega
      have h3 : n ≠ N := by omega
      simp [lval, h2, h3]
    · simp [armTile] at hte

/-! ## The prefix invariant -/

/-- Prefix invariant: every occupied cell is some `lpos N n` carrying `lval N n`, and every
earlier cell of `L` is occupied. -/
def TInv (c : RawAssembly 2 (GluePort (Label.{u} N))) : Prop :=
  ∀ p t, c p = some t →
    ∃ n, p = lpos N n ∧ t = lval.{u} N n ∧ ∀ i, i ≤ n → c (lpos N i) ≠ none

theorem tinv_seed : TInv.{u} N (seed.{u} N) := by
  intro p t hp
  by_cases hpo : p = Position.origin
  · subst hpo
    rw [seed, System.SingletonRoot.raw_root] at hp
    cases hp
    refine ⟨0, (lpos_zero N).symm, by simp [lval], fun i hi => ?_⟩
    have : i = 0 := by omega
    subst this
    rw [lpos_zero, seed, System.SingletonRoot.raw_root]
    simp
  · rw [seed, System.SingletonRoot.raw_of_ne _ hpo] at hp
    cases hp

theorem tinv_place {c : RawAssembly 2 (GluePort (Label.{u} N))} (hc : TInv.{u} N c)
    {p : Pos} {tile : TileType 2 (GluePort (Label.{u} N))}
    (htile : tile ∈ tileSet.{u} N) (hvac : c p = none) (e : Direction 2)
    {t' : TileType 2 (GluePort (Label.{u} N))}
    (hnb : c (Position.translate e.step p) = some t')
    (hbond : 0 < bondStrength (system.{u} N).glue.interactionLaw tile t' e) :
    TInv.{u} N (c.place p tile) := by
  have hsub : Configuration.IsSubconfiguration c (c.place p tile) :=
    Configuration.isSubconfiguration_place hvac
  have hkeep : ∀ x, c x ≠ none → c.place p tile x ≠ none := by
    intro x hx
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hx
    rw [hsub x t ht]
    simp
  intro q t hq
  by_cases hqp : q = p
  · subst hqp
    rw [Configuration.place_same] at hq
    cases hq
    obtain ⟨n, hn, ht', hall⟩ := hc _ t' hnb
    obtain ⟨g, hg1, hg2, _⟩ :=
      ((system.{u} N).glue.bond_pos_iff (tile e) (t' e.opposite)).mp hbond
    rw [ht'] at hg2
    rcases step_key N htile hn hg2 hg1 with ⟨hp, htl⟩ | ⟨i, hi, hp⟩
    · refine ⟨n + 1, hp, htl, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i (n + 1) with h | h
      · exact hkeep _ (hall i (by omega))
      · have : i = n + 1 := by omega
        subst this
        rw [← hp, Configuration.place_same]
        simp
    · exact absurd hvac (by rw [hp]; exact hall i (by omega))
  · rw [Configuration.place_of_ne c tile hqp] at hq
    obtain ⟨n, hn, ht, hall⟩ := hc q t hq
    exact ⟨n, hn, ht, fun i hi => hkeep _ (hall i hi)⟩

theorem tinv_of_finiteProduces {τ : (system.{u} N).State}
    (h : (system.{u} N).FiniteProduces (system.{u} N).seedState τ) : TInv.{u} N τ.1 := by
  change Relation.ReflTransGen (system.{u} N).OneStep _ τ at h
  induction h with
  | refl => exact tinv_seed N
  | @tail before after _ hstep ih =>
      rcases ((system.{u} N).oneStep_iff_exists_canAttach before after).mp hstep with
        ⟨p, tile, hattach, rfl⟩
      rw [System.attachState_val]
      obtain ⟨htile, hen⟩ := hattach
      have hen1 : EnabledAt 1 (system.{u} N).glue.interactionLaw before.1 p tile := hen
      rcases (enabledAt_one_iff _ _ _ _).mp hen1 with ⟨hvac, e, hside⟩
      rcases exists_neighbor_of_contribution_pos hside with ⟨t', ht'⟩
      have hbond : 0 < bondStrength (system.{u} N).glue.interactionLaw tile t' e := by
        unfold SupportingSide contribution at hside
        rw [ht'] at hside
        exact hside
      exact tinv_place N ih htile hvac e ht' hbond

/-- **D1, the `T_N` prefix lemma.**  In every producible state of `T_N` each occupied cell
is some `lpos N n`, carries `lval N n`, and all earlier cells of `L` are occupied. -/
theorem tinv_of_producible {τ : (system.{u} N).State} (h : (system.{u} N).Producible τ) :
    TInv.{u} N τ.1 := by
  rcases h with hfin | ⟨run, rfl⟩
  · exact tinv_of_finiteProduces N hfin
  · intro p t hp
    rw [System.OmegaSequence.limitState_val] at hp ⊢
    obtain ⟨k, hk⟩ := (run.limitRaw_eq_some_iff _ p t).mp hp
    obtain ⟨n, hn, ht, hall⟩ :=
      tinv_of_finiteProduces N (run.finiteProduces_state k) p t hk
    refine ⟨n, hn, ht, fun i hi => ?_⟩
    obtain ⟨t2, ht2⟩ := Option.ne_none_iff_exists'.mp (hall i hi)
    rw [run.stage_le_limitRaw _ k _ _ ht2]
    simp

/-- The tile of a producible `T_N` state at the `j`-th cell is `lval N j`. -/
theorem value_eq_lval {τ : (system.{u} N).State} (h : (system.{u} N).Producible τ)
    {j : ℕ} {t : TileType 2 (GluePort (Label.{u} N))} (hj : τ.1 (lpos N j) = some t) :
    t = lval.{u} N j := by
  obtain ⟨n, hn, ht, _⟩ := tinv_of_producible N h _ t hj
  rw [lpos_injective N hn]
  exact ht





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
import Definitions.Def_MW17_defs
-/
/- Source lemmas.NLarge; source SHA256 9a25d734b4b9a4e624cc630e1e4128b8237a8267d440c9dcc4db071d6442f1eb -/
section
set_option autoImplicit false


/-!
# THEOREM N-LARGE for the MW17 Section 6 node

If a planar system `S` simulates the flipped-L system `T_N` at block size `m` in the node's
tile-type-level sense (`EquivalentProductions` with the same-dimension slice), then
`N + 3 ≤ |S.tileSet| ^ (m^2)`.

Proof (cold audit A-ASTRA-AUDIT-OPUS, sections 2-4).  Only the completeness half of
`producible_images` and the validity field of the representation are used.

1. `FlippedL.exists_prefix_state`: the `N + 3`-tile prefix of the flipped L (seed, the `N` arm
   tiles, the corner and one column tile) is the value set of a producible state of `T_N`.  It is
   built by `replayPositivePath` from the seed state along the explicit positive-bond route.
2. Completeness gives a source producible `α` whose canonical blocks at these `N + 3`
   positions decode to `N + 3` pairwise distinct target tile types
   (`FlippedL.prefixVal_injective`).
3. `card_le_of_distinct_decodes`: complete every block content of `α` by a fixed inventory tile.
   Two positions with equal completions would give two contents with a common extension and
   distinct decoded values, contradicting `Representation.decode_eq_of_common_extension`.  So the
   completion map is injective into `Offset 2 m → S.tileSet`, of cardinality `q ^ (m^2)`.

Corollaries: the conclusion of `MW17.section6_blocker` holds (its hypotheses are inconsistent)
whenever `|S.tileSet| ^ (m^2) < N + 3`, in particular for `m = 1` under the node's
`20 * (|S.tileSet| + 1) ≤ N`.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w x

/-! ## 1. Pigeonhole over completed block contents -/



/-! ## 2. The `N + 3`-tile prefix of the flipped L is producible -/

namespace FlippedL

variable (N : ℕ)











theorem translate_west_step (x y : ℤ) :
    Position.translate west.step (![x + 1, y] : Pos) = ![x, y] := by
  funext i
  fin_cases i <;>
    simp [Position.translate, Direction.step, west, AxisSign.coefficient]



/-- A positive route step of `T_N` from matching glues on facing sides. -/
theorem routeStep {parent child : Pos × TileType 2 (GluePort (Label.{u} N))}
    (dir : Direction 2) (g : Label.{u} N)
    (hpos : Position.translate dir.step child.1 = parent.1)
    (hc : child.2 dir = some g) (hp : parent.2 dir.opposite = some g) :
    PositiveRouteStep (system.{u} N).glue.interactionLaw parent child := by
  refine ⟨dir, hpos, ?_⟩
  show 0 < (system.{u} N).glue.bond (child.2 dir) (parent.2 dir.opposite)
  rw [hc, hp, GluePhysics.bond_same]
  exact Nat.one_pos



















/-! ## 3. The `N + 3` prefix tiles are pairwise distinct -/













end FlippedL

/-! ## 4. THEOREM N-LARGE -/



/-! ## 5. Corollaries for the Section 6 node -/





end MW17








end

/- Original source header (imports hoisted; attribution retained):
import lemmas.TNPrefix
import lemmas.NLarge
-/
/- Source lemmas.Alive; source SHA256 da7e52649dcb96cdbabcc4b2af6ad2a3d8df3b6a85dd00891804496fc402b33f -/
section
set_option autoImplicit false


/-!
# The open step of node GB4, fixed as a Lean statement

* `Alive R S`: from every producible state `β` of the simulator `S`, every target cell
  `(k, 0)` of the flipped L with `1 ≤ k ≤ N + 1` is still reachable: some producible
  extension of `β` has a represented image (slice `sameDimension 2`) containing `(k, 0)`,
  i.e. block `(k, 0)` decodes.
* `alive_of_equivalentProductions`: `EquivalentProductions R (sameDimension 2) S T_N` implies
  `Alive R S`.  Proof: take a terminal extension `γ` of `β`
  (`System.exists_terminalExtension`, finite or omega); `γ` is producible
  (`System.Produces.trans`); its image is a terminal producible `T_N` state
  (`terminal_sound`); a terminal producible `T_N` state contains every cell `lpos N k`,
  `k ≤ N + 1` (`terminal_full`, from D1 and one forward attachment).
* `OpenStep`: no temperature-one production core of `T_N` (`20 (q + 1) ≤ N`) is `Alive`.
* `section6_blocker_of_openStep`: `OpenStep` gives the exact statement of
  `MW17.section6_blocker` (ex falso through `alive_of_equivalentProductions`).
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

namespace FlippedL

variable (N : ℕ)

theorem lval_east {j : ℕ} (hj : j ≤ N) : lval.{u} N j east = some (glue.{u} N j) := by
  unfold lval
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · simp [seedTile]
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [if_neg (by omega), if_pos hj]
    simp [armTile]

theorem lval_west_succ {j : ℕ} (hj : j ≤ N) :
    lval.{u} N (j + 1) west = some (glue.{u} N j) := by
  unfold lval
  by_cases h : j + 1 ≤ N
  · rw [if_neg (by omega), if_pos h]
    simp [armTile]
  · rw [if_neg (by omega), if_neg h, if_pos (by omega)]
    obtain rfl : j = N := by omega
    simp [cornerTile]

theorem lval_mem (n : ℕ) : lval.{u} N n ∈ tileSet.{u} N := by
  unfold lval
  split_ifs with h0 h1 h2
  · simp [tileSet]
  · simp only [tileSet, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    exact Or.inr (Or.inr (Or.inr ⟨n - 1, by omega, rfl⟩))
  · simp [tileSet]
  · simp [tileSet]

/-- Consecutive cells of the horizontal arm (and the corner) are joined by a positive step. -/
theorem step_lval {j : ℕ} (hj : j ≤ N) :
    PositiveRouteStep (system.{u} N).glue.interactionLaw (lpos N j, lval.{u} N j)
      (lpos N (j + 1), lval.{u} N (j + 1)) := by
  refine routeStep N west (glue.{u} N j) ?_ (lval_west_succ N hj) ?_
  · show Position.translate west.step (lpos N (j + 1)) = lpos N j
    rw [lpos_of_le N (by omega), lpos_of_le N (by omega), Nat.cast_succ]
    exact translate_west_step _ _
  · rw [west_opposite]
    exact lval_east N hj

/-- **A terminal producible `T_N` state contains the whole horizontal arm and the corner.** -/
theorem terminal_full {τ : (system.{u} N).State} (hτ : (system.{u} N).Producible τ)
    (hterm : (system.{u} N).Terminal τ) : ∀ k, k ≤ N + 1 → τ.1 (lpos N k) ≠ none
  | 0, _ => by
      have hsub : Configuration.IsSubconfiguration (system.{u} N).seed τ.1 :=
        System.Produces.isSubconfiguration _ hτ
      have hseed : (system.{u} N).seed Position.origin = some (seedTile.{u} N) := by
        show System.SingletonRoot.raw Position.origin (seedTile.{u} N) Position.origin = _
        exact System.SingletonRoot.raw_root _ _
      rw [lpos_zero, hsub Position.origin (seedTile.{u} N) hseed]
      simp
  | j + 1, hj => by
      intro hv
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (terminal_full hτ hterm j (by omega))
      obtain rfl := value_eq_lval N hτ ht
      have hatt := System.CanAttach.of_positiveRouteStep (system.{u} N) rfl τ
        (parent := (lpos N j, lval.{u} N j)) (child := (lpos N (j + 1), lval.{u} N (j + 1)))
        ht (lval_mem N (j + 1)) hv (step_lval N (by omega))
      exact ((system.{u} N).terminal_iff_no_canAttach τ).mp hterm _ _ hatt

end FlippedL









end MW17





end

/- Original source header (imports hoisted; attribution retained):
import lemmas.TNPrefix
-/
/- Source lemmas.M2Core; source SHA256 6a31193f39c7ad62e81691f1bd6795e1ed4fee53ecc5693bed0720f8bd9a6eb1 -/
section
set_option autoImplicit false


/-!
# Infrastructure for THEOREM M2: images, halo, transplant and the entry-datum count

Throughout, `S` is a planar system, `R` a block representation at scale `m` into the tile types
of the flipped-L system `T_N`, and `hcore` the production core (soundness, completeness, clean)
of `S` against `T_N` (`Simulation.ProductionCore`, a consequence of `EquivalentProductions`).

* `img_val`, `img_lt`, `img_occ_le`: the decoded image of a producible state is a `T_N`
  prefix (D1, `FlippedL.tinv_of_producible`, via soundness).
* `seed_image_none`: the seed decodes to nothing at `(j, 0)`, `j ≥ 1` (seed normalisation, via
  completeness at the `T_N` seed).  `empty_undefined`: the empty block decodes to nothing.
* `halo`: if `(j, 0)` is not decoded, every tile lies in a block of column `≤ j`, and in row `0`
  when its block column is `j`.
* `grow`, `replay_grow`: the configuration obtained by placing a list of tiles, and
  temperature-one replay of a positive labelled route onto a state.
* `IsEntry`, `cross`: an entry at column `k` (a finitely produced state `D` with block `(k, 0)`
  empty and a parent tile `P` at `(mk - 1, y)`, plus a positive route inside block `(k, 0)`
  whose growth decodes block `(k, 0)`).  Two entries with the same datum `(P, y)` at different
  columns `k, k' ≤ N + 1` contradict soundness: the route translated by `(m (k' - k), 0)` replays
  on the second state and makes block `(k', 0)` decode `lval k ≠ lval k'` (TRANSPLANT/CROSS).
* `card_le_of_entries`: if every column `2..N+1` has an entry, then `N ≤ |S.tileSet| * m`.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

/-! ## Growing a list of placements -/

section Grow













end Grow

section Replay







end Replay

/-! ## Images of producible states -/

section Image

variable {Label : Type v} [DecidableEq Label] {S : System 2 Label} {N : ℕ} {m : ℕ+}
  {R : Representation 2 2 m (TileType 2 (GluePort Label))
    (TileType 2 (GluePort (FlippedL.Label.{u} N)))}
  (hcore : Simulation.ProductionCore R (SliceEmbedding.sameDimension 2) S
    (FlippedL.system.{u} N))

include hcore















/-- Completeness at the `T_N` seed. -/
theorem seed_preimage :
    ∃ α0 : S.State, S.Producible α0 ∧
      R.represented (SliceEmbedding.sameDimension 2) α0.1 = FlippedL.seed.{u} N := by
  obtain ⟨α0, h0, himg⟩ :=
    hcore.complete (FlippedL.system.{u} N).seedState (System.seed_producible _)
  exact ⟨α0, h0, himg⟩



/-- The empty block decodes to nothing. -/
theorem empty_undefined : R.EmptyUndefined := by
  obtain ⟨α0, h0, himg⟩ := seed_preimage hcore
  have hfinT : (R.represented (SliceEmbedding.sameDimension 2) α0.1).support.Finite := by
    rw [himg]
    exact (FlippedL.system.{u} N).seed_finite
  have hfin : α0.1.support.Finite :=
    finite_support_of_mapsCleanlyTo (hcore.clean α0 h0) hfinT
  haveI : Infinite (Geometry.Position 2) :=
    Infinite.of_injective (fun z : ℤ => (fun _ => z : Fin 2 → ℤ))
      (fun a b h => congrFun h 0)
  exact R.emptyUndefined_of_finite_supports _ α0.1 hfin hfinT



end Image

/-! ## Entries and the transplant/cross lemma -/

section Cross













end Cross

end MW17









end

/- Original source header (imports hoisted; attribution retained):
import lemmas.UniversalEastFence
import lemmas.M2Core
-/
/- Source lemmas.WholeSeedCage; source SHA256 34a2ef71f455d16cae1d3123956916c380081d5af3753cf5e7c7ee7c4240f34f -/
section
set_option autoImplicit false


/-!
WholeSeedCage. Confine the WHOLE original source seed in BOTH physical axes
using only the existing full-domain persistent ProductionCore.

No supplied seed-image origin equality/axiom.
No shrinking the source seed to a singleton root.
No terminal-only clean condition, no vertical Alive.
No alteration of the original 2D temperature-one system or T_N.

The intermediate source-preimage alpha is allowed to be finite or omega
producible, exactly as in hcore.complete / System.Producible.
-/

namespace MW17
namespace WholeSeedCage

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v
variable {Label : Type v} [DecidableEq Label]

/-- Original Core COMPLETENESS at the genuine target seed, together
    with immutable growth and the original R.valid, forces the
    represented WHOLE source seed below the target's singleton seed.

    We do not claim equality of images or even that the source
    seed already decodes the origin. -/
theorem core_represented_source_seed_le_target_seed
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N)) :
    Configuration.IsSubconfiguration
      (R.represented (SliceEmbedding.sameDimension 2) S.seed)
      (FlippedL.seed.{u} N) := by
  -- The source preimage is obtained by the ACTUAL Core.complete field,
  -- not from a separate seed-decoding assumption.
  obtain ⟨alpha, halpha, himage⟩ :=
    hcore.complete (FlippedL.system.{u} N).seedState
      (System.seed_producible _)
  have hseedSub :
      Configuration.IsSubconfiguration S.seed alpha.1 :=
    System.Produces.isSubconfiguration S halpha
  have himageSub :=
    R.represented_mono (SliceEmbedding.sameDimension 2) hseedSub
  -- FlippedL.system.seedState.1 is definitionally FlippedL.seed N.
  change R.represented (SliceEmbedding.sameDimension 2) alpha.1 =
    FlippedL.seed.{u} N at himage
  rw [himage] at himageSub
  exact himageSub

/-- A decoded original WHOLE-seed macroblock can only be the
    target origin. The represented source seed may also be empty. -/
theorem core_source_seed_decodes_only_origin
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    {q : Pos} {target : TileType 2 (GluePort (FlippedL.Label.{u} N))}
    (hdecode :
      R.represented (SliceEmbedding.sameDimension 2) S.seed q =
        some target) :
    q = Position.origin := by
  have htarget :
      FlippedL.seed.{u} N q = some target :=
    (core_represented_source_seed_le_target_seed
      S N m R hcore) q target hdecode
  by_contra hne
  rw [FlippedL.seed,
    System.SingletonRoot.raw_of_ne _ hne] at htarget
  cases htarget

/-- Every occupied original seed macroblock has both full-grid
    coordinates in [-1,1]. The origin-pinned clean case is explicitly
    included; a nonorigin occupied macroblock needs an ACTUALLY
    represented target-seed origin within one native grid FACE. -/
theorem core_whole_seed_block_cage
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (p : Pos) (srcTile : TileType 2 (GluePort Label))
    (hseed : S.seed p = some srcTile) :
    (-1 : ℤ) ≤ blockIndex m p 0 ∧
      blockIndex m p 0 ≤ 1 ∧
      (-1 : ℤ) ≤ blockIndex m p 1 ∧
      blockIndex m p 1 ≤ 1 := by
  have hseedProd : S.Producible S.seedState :=
    System.seed_producible S
  have hpOcc : S.seedState.1 p ≠ none := by
    change S.seed p ≠ none
    rw [hseed]
    simp
  have hblockOcc :
      OccupiedBlock m S.seedState.1 (blockIndex m p) :=
    (occupiedBlock_iff_exists_physical S.seedState.1 _).mpr
      ⟨p, (mem_cells_iff m _ p).mpr rfl, hpOcc⟩

  by_cases hzero : blockIndex m p = Position.origin
  · -- The native origin block has quotient coordinates zero on BOTH axes.
    rw [hzero]
    simp only [Position.origin_apply]
    omega
  · obtain ⟨q, hrepresented, hface⟩ :=
      MapsCleanlyTo.nearRepresented_of_occupiedBlock
        (hcore.clean S.seedState hseedProd)
        hzero hblockOcc
    rw [SliceEmbedding.sameDimension_embed] at hface
    obtain ⟨target, hdecoded⟩ :=
      Option.ne_none_iff_exists'.mp hrepresented
    have hqOrigin : q = Position.origin :=
      core_source_seed_decodes_only_origin S N m R hcore
        (q := q) (target := target) (by simpa using hdecoded)
    rw [hqOrigin] at hface
    rcases hface with heq | ⟨e, he⟩
    · -- Same macroblock as the represented target seed origin.
      rw [heq]
      simp only [Position.origin_apply]
      omega
    · -- Exactly ONE of east, west, north, south; not diagonal fuzz.
      have hx := congrFun he (0 : Fin 2)
      have hy := congrFun he (1 : Fin 2)
      simp only [Position.translate_apply,
        Position.origin_apply] at hx hy
      rcases dir_cases e with rfl | rfl | rfl | rfl <;>
        simp only [east_step_zero, east_step_one,
          west_step_zero, west_step_one,
          north_step_zero, north_step_one,
          south_step_zero, south_step_one] at hx hy <;>
        omega

/-- WHOLE ORIGINAL SOURCE SEED, including every original root/resident
    and arbitrary finite stable seed shape: exact physical box
        [-m,2m) × [-m,2m).
    We use native Euclidean block indexing, valid also at negative
    coordinates and at m=1. No target-seed image assumption. -/
theorem core_whole_original_seed_cage
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (p : Pos) (srcTile : TileType 2 (GluePort Label))
    (hseed : S.seed p = some srcTile) :
    -scaleInt m ≤ p 0 ∧ p 0 < 2 * scaleInt m ∧
      -scaleInt m ≤ p 1 ∧ p 1 < 2 * scaleInt m := by
  obtain ⟨hxlo, hxhi, hylo, hyhi⟩ :=
    core_whole_seed_block_cage S N m R hcore p srcTile hseed

  have hcoordX :=
    coordinate_bounds_of_blockIndex_eq m p (0 : Fin 2)
      (blockIndex m p 0) rfl
  have hcoordY :=
    coordinate_bounds_of_blockIndex_eq m p (1 : Fin 2)
      (blockIndex m p 1) rfl
  have hscale : 0 ≤ scaleInt m := le_of_lt (scaleInt_pos m)

  have hmulXlo :
      scaleInt m * (-1 : ℤ) ≤
        scaleInt m * blockIndex m p 0 :=
    mul_le_mul_of_nonneg_left hxlo hscale
  have hmulXhi :
      scaleInt m * (blockIndex m p 0 + 1) ≤
        scaleInt m * (2 : ℤ) :=
    mul_le_mul_of_nonneg_left (by omega) hscale
  have hmulYlo :
      scaleInt m * (-1 : ℤ) ≤
        scaleInt m * blockIndex m p 1 :=
    mul_le_mul_of_nonneg_left hylo hscale
  have hmulYhi :
      scaleInt m * (blockIndex m p 1 + 1) ≤
        scaleInt m * (2 : ℤ) :=
    mul_le_mul_of_nonneg_left (by omega) hscale

  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      -scaleInt m = scaleInt m * (-1 : ℤ) := by ring
      _ ≤ scaleInt m * blockIndex m p 0 := hmulXlo
      _ ≤ p 0 := hcoordX.1
  · calc
      p 0 < scaleInt m * (blockIndex m p 0 + 1) := hcoordX.2
      _ ≤ scaleInt m * (2 : ℤ) := hmulXhi
      _ = 2 * scaleInt m := by ring
  · calc
      -scaleInt m = scaleInt m * (-1 : ℤ) := by ring
      _ ≤ scaleInt m * blockIndex m p 1 := hmulYlo
      _ ≤ p 1 := hcoordY.1
  · calc
      p 1 < scaleInt m * (blockIndex m p 1 + 1) := hcoordY.2
      _ ≤ scaleInt m * (2 : ℤ) := hmulYhi
      _ = 2 * scaleInt m := by ring

/-- Universal support formulation: not merely one chosen seed root. -/
theorem core_whole_original_seed_support_cage
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N)) :
    ∀ p ∈ S.seed.support,
      -scaleInt m ≤ p 0 ∧ p 0 < 2 * scaleInt m ∧
        -scaleInt m ≤ p 1 ∧ p 1 < 2 * scaleInt m := by
  intro p hp
  obtain ⟨srcTile, hseed⟩ := Option.ne_none_iff_exists'.mp hp
  exact core_whole_original_seed_cage
    S N m R hcore p srcTile hseed









end WholeSeedCage
end MW17











end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.ShapeFacts
import lemmas.WholeSeedCage
-/
/- Source Lemmas.SeedBelow; source SHA256 197d898fa6b2b0fb4604101c677f8a359b9ce18a8a4975e513e49302d312f0b3 -/
section
set_option autoImplicit false


/-!
# F5 (frozen target): SeedBelow for the source seed

`hbelow` of the combination theorem (ANSWER §15 L3) in the frozen vocabulary: under the frozen
`thm_6_1` binders, every source seed cell is below `hHeight m = 10m`, and also strictly below
`hHeight m - 1` (the batch1 form `y(q) + 1 < h`).  Obtained from the whole-seed cage
`MW17.WholeSeedCage.core_whole_original_seed_support_cage` (p2m, compiled clean), which gives
`p 1 < 2m`; no singleton-seed fact is needed.

Consumers: F17 (`hbelow`), F18/F19 (`hseed`), F22.
-/

namespace MW17.SeedBelow

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v
variable {Label : Type v} [DecidableEq Label]

theorem seed_below (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m) :
    ∀ q, S.seed q ≠ none → q 1 + 1 < hHeight m := by
  intro q hq
  have hc := hEP.cage q hq
  have hm := scaleInt_pos m
  have hh : hHeight m = 10 * scaleInt m := rfl
  omega

/-- The form `hbelow` of the combination theorem. -/
theorem seed_lt_hHeight (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m) :
    ∀ q, S.seed q ≠ none → q 1 < hHeight m := fun q hq => by
  have := seed_below S N m hEP q hq
  omega



end MW17.SeedBelow

end

/- Original source header (imports hoisted; attribution retained):
import lemmas.TNPrefix
import Mathlib.Tactic.Linarith
-/
/- Source lemmas.Z3Zone; source SHA256 db443d821ec313524a9de46aefb69bb7b294eb1b0ddf16da340e61304a491ba8 -/
section
set_option autoImplicit false


/-!
# Z3: every tile of a producible simulator assembly lies in the simulation zone

`MW17.zone_of_producible` (statement verbatim from `Theorems/Z3_Zone.lean`).  Proof: the block
`b = blockIndex m p` of an occupied cell is occupied; clean mapping puts `b` at the origin or
within one face of a represented target cell `q`; the represented image is `T_N`-producible, so
`q = lpos N n` lies on the flipped L; the blocks within one face of the L lie in the block
version of `A ∪ B ∪ C`, and Euclidean division turns block bounds into cell bounds.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

namespace Z3

theorem cell_lo_hi (s x : ℤ) (hs : 0 < s) : s * (x / s) ≤ x ∧ x ≤ s * (x / s) + s - 1 := by
  have h1 := Int.mul_ediv_add_emod x s
  have h2 := Int.emod_nonneg x (ne_of_gt hs)
  have h3 := Int.emod_lt_of_pos x hs
  constructor <;> linarith

/-- Block version of the zone `A ∪ B ∪ C`. -/
def BlockOK (N : ℕ) (b : Pos) : Prop :=
  (0 ≤ b 0 ∧ b 0 ≤ (N : ℤ) + 1 ∧ -1 ≤ b 1 ∧ b 1 ≤ 1) ∨ (b 0 = -1 ∧ b 1 = 0) ∨
    ((N : ℤ) ≤ b 0 ∧ b 0 ≤ (N : ℤ) + 2 ∧ 0 ≤ b 1)

theorem zone_of_block (m : ℕ+) (N : ℕ) (p : Pos)
    (hb : BlockOK N (fun i => p i / ((m : ℕ) : ℤ))) : p ∈ simulationZone m N := by
  have hs : (0 : ℤ) < ((m : ℕ) : ℤ) := by exact_mod_cast m.pos
  obtain ⟨l0, u0⟩ := cell_lo_hi ((m : ℕ) : ℤ) (p 0) hs
  obtain ⟨l1, u1⟩ := cell_lo_hi ((m : ℕ) : ℤ) (p 1) hs
  simp only [BlockOK] at hb
  simp only [simulationZone, Set.mem_setOf_eq]
  generalize p 0 / ((m : ℕ) : ℤ) = b0 at hb l0 u0
  generalize p 1 / ((m : ℕ) : ℤ) = b1 at hb l1 u1
  rcases hb with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · have k1 := mul_le_mul_of_nonneg_left h1 hs.le
    have k2 := mul_le_mul_of_nonneg_left h2 hs.le
    have k3 := mul_le_mul_of_nonneg_left h3 hs.le
    have k4 := mul_le_mul_of_nonneg_left h4 hs.le
    left
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · subst h1 h2
    right; left
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · have k1 := mul_le_mul_of_nonneg_left h1 hs.le
    have k2 := mul_le_mul_of_nonneg_left h2 hs.le
    have k3 := mul_le_mul_of_nonneg_left h3 hs.le
    right; right
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem blockOK_of_near (N : ℕ) (b q : Pos)
    (hq : (q 1 = 0 ∧ 0 ≤ q 0 ∧ q 0 ≤ (N : ℤ) + 1) ∨ (q 0 = (N : ℤ) + 1 ∧ 0 ≤ q 1))
    (hnear : WithinOneFace b q) : BlockOK N b := by
  unfold BlockOK
  rcases hnear with rfl | ⟨e, he⟩
  · omega
  · have h0 := congrFun he 0
    have h1 := congrFun he 1
    simp only [Position.translate_apply] at h0 h1
    rcases dir_cases e with rfl | rfl | rfl | rfl <;>
      simp only [east_step_zero, east_step_one, west_step_zero, west_step_one, north_step_zero,
        north_step_one, south_step_zero, south_step_one] at h0 h1 <;> omega

end Z3

open Z3 in
/-- **Z3 / Z4** (PLAN §3 rows Z2-Z3; F r01 §3.3 Z3-Z4; MW17 Figure 4.1, L1790-1794): under the
fixed-target setup every tile of every producible simulator assembly lies in the physical
zone `A ∪ B ∪ C`. -/
theorem zone_of_producible.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (α : S.State) (hα : S.Producible α) (p : Pos) (hp : p ∈ α.1.support) :
    p ∈ simulationZone m N := by
  have hocc : OccupiedBlock m α.1 (blockIndex m p) :=
    (occupiedBlock_iff_exists_physical α.1 (blockIndex m p)).2
      ⟨p, (mem_cells_iff m (blockIndex m p) p).2 rfl, hp⟩
  apply zone_of_block m N p
  change BlockOK N (blockIndex m p)
  rcases hEP.clean α hα with horigin | hreg
  · rw [horigin _ hocc]
    have h0 : (Geometry.Position.origin : Pos) 0 = 0 := rfl
    have h1 : (Geometry.Position.origin : Pos) 1 = 0 := rfl
    unfold BlockOK
    omega
  · obtain ⟨q, hqsupp, hnear⟩ := hreg _ hocc
    obtain ⟨τ, hτ, hτeq⟩ := hEP.image_sound hα
    have hτq : τ.1 q ≠ none := by rw [hτeq]; exact hqsupp
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hτq
    obtain ⟨n, hn, -, -⟩ := FlippedL.tinv_of_producible N hτ q t ht
    have hqL : (q 1 = 0 ∧ 0 ≤ q 0 ∧ q 0 ≤ (N : ℤ) + 1) ∨ (q 0 = (N : ℤ) + 1 ∧ 0 ≤ q 1) := by
      rw [hn]
      rcases FlippedL.lpos_coords N n with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> omega
    exact blockOK_of_near N _ q hqL hnear

end MW17

end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.ShapeFacts
import Lemmas.CurveKit
import Lemmas.GrowsProduced
import Lemmas.SeedBelow
import lemmas.Z3Zone
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Set.Infinite
-/
/- Source Lemmas.F9PUFinite; source SHA256 13285cc33d4e0430180c6407e07ef35991de50cc3ca5b79f678da672b527c847 -/
section
set_option autoImplicit false


/-!
# F9: `PU` is finite (ANSWER-d8 §9.1 (H2), statement S16)

Every tile of an h-successful path is at height at most `h`: the first tile is adjacent to a
seed cell below `h`, heights change by at most one along the path, and only the last tile is
at height `h`.  So the tiles of such a path lie in a finite set, and a path has no repeated
tile, which leaves finitely many lists.
-/

namespace MW17.F9

open Tile Tile.ATAM Tile.Geometry Tile.Blocks MW17 MW17.Curve

universe u v

variable {Label : Type v} [DecidableEq Label]

/-- Heights along an h-successful path are at most `h`. -/
theorem height_le (S : System 2 Label) (m : ℕ+)
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    {P : List (PTile Label)} (hP : HSuccessful S m P) :
    ∀ i, i < P.length → ps P i 1 ≤ hHeight m := by
  obtain ⟨⟨hpath, -, -, ⟨q, t, hq, hint⟩, -⟩, hlast⟩ := hP
  intro i
  induction i with
  | zero =>
    intro _
    have hq' : S.seed q ≠ none := by
      intro h
      have h' : S.seedState.1 q = none := h
      rw [h'] at hq
      cases hq
    have h1 := hbelow q hq'
    have hn := (nbr_iff _ _).1 (nbr_of_interacts hint)
    have h2 : ps P 0 1 = (tl P 0).1 1 := rfl
    simp only at hn
    omega
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 : ps P i 1 ≠ hHeight m := fun e => by
      have := (hlast i (by omega)).1 e
      omega
    have hn := (nbr_iff _ _).1 (nbr_of_isPath hpath hi)
    omega

/-- Lists without repetition over a finite set are finitely many. -/
theorem finite_nodup_lists {α : Type*} (F : Finset α) :
    {l : List α | l.Nodup ∧ ∀ a ∈ l, a ∈ F}.Finite := by
  classical
  have h : {l : List F | l.length ≤ F.card}.Finite := List.finite_length_le F F.card
  refine (h.image (List.map Subtype.val)).subset ?_
  rintro l ⟨hnd, hmem⟩
  refine ⟨l.attachWith (· ∈ F) hmem, ?_, ?_⟩
  · have hsub : l.toFinset ⊆ F := fun a ha => hmem a (List.mem_toFinset.1 ha)
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd] at hc
    simpa using hc
  · simp

/-- **S16.** `PU` is finite when every path growing from the seed stays in a set with finitely
many cells of height at most `h`. -/
theorem pu_finite (S : System 2 Label) (m : ℕ+) (Z : Set MW17.Pos)
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hfinZ : (Z ∩ {p | p 1 ≤ hHeight m}).Finite)
    (hZ : ∀ P : List (PTile Label), GrowsFrom S S.seedState P → ∀ a ∈ P, a.1 ∈ Z) :
    {P : List (PTile Label) | HSuccessful S m P}.Finite := by
  classical
  refine (finite_nodup_lists (hfinZ.toFinset ×ˢ S.tileSet)).subset ?_
  intro P hP
  have hP' : HSuccessful S m P := hP
  have hG := hP'.1
  refine ⟨?_, ?_⟩
  · refine List.pairwise_iff_getElem.2 ?_
    intro i j hi hj hij e
    have hi' : tl P i = P[i] := by simp [tl, hi]
    have hj' : tl P j = P[j] := by simp [tl, hj]
    have := hG.1.2 i j hi hj (by simp only [ps, hi', hj', e])
    omega
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    have hi' : tl P i = P[i] := by simp [tl, hi]
    have hh := height_le S m hbelow hP' i hi
    simp only [ps, hi'] at hh
    simp only [Finset.mem_product, Set.Finite.mem_toFinset]
    exact ⟨⟨hZ P hG _ ha, hh⟩, hG.2.2.2.2 _ ha⟩

/-- The simulation zone has finitely many cells of height at most `h`. -/
theorem finite_zone (m : ℕ+) (N : ℕ) :
    (simulationZone m N ∩ {p | p 1 ≤ hHeight m}).Finite := by
  have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast m.pos
  have hN : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
  have hbox := (Set.finite_Icc (-(m : ℤ)) (((N : ℤ) + 3) * m)).prod
    (Set.finite_Icc (-(m : ℤ)) (10 * (m : ℤ)))
  have hinj : Set.InjOn (fun p : MW17.Pos => (p 0, p 1))
      ((fun p : MW17.Pos => (p 0, p 1)) ⁻¹'
        (Set.Icc (-(m : ℤ)) (((N : ℤ) + 3) * m) ×ˢ Set.Icc (-(m : ℤ)) (10 * (m : ℤ)))) := by
    intro p _ q _ e
    simp only [Prod.mk.injEq] at e
    exact pos_ext e.1 e.2
  refine (hbox.preimage hinj).subset ?_
  rintro p ⟨hz, hh⟩
  have h2 : ((N : ℤ) + 2) * m ≤ ((N : ℤ) + 3) * m := by nlinarith
  have h3 : (0 : ℤ) ≤ (N : ℤ) * m := by positivity
  have h4 : ((N : ℤ) + 3) * m = (N : ℤ) * m + 3 * m := by ring
  simp only [hHeight, Set.mem_setOf_eq] at hh
  simp only [simulationZone, Set.mem_setOf_eq] at hz
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc]
  rcases hz with h | h | h <;> omega

/-- **S16 in the instance** (node F9, the `hfin` input of the combination theorem). -/
theorem pu_finite_instance (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m) :
    {P : List (PTile Label) | HSuccessful S m P}.Finite := by
  refine pu_finite S m (simulationZone m N) (MW17.SeedBelow.seed_lt_hHeight S N m hEP)
    (finite_zone m N) ?_
  intro P hP a ha
  obtain ⟨β, hβ, hβP⟩ := GrowsProduced.growsFrom_seed_producible S htemp hP
  apply hEP.zone_mem β hβ
  show β.1 a.1 ≠ none
  rw [hβP a ha]
  exact Option.some_ne_none _

end MW17.F9

end

/- Original source header (imports hoisted; attribution retained):
import lemmas.M2Core
import lemmas.NLarge
-/
/- Source lemmas.M2; source SHA256 9ef8021ca7172c5dad051ad8e9db84b8ddce3e987eee680c473afa5972bc702f -/
section
set_option autoImplicit false


/-!
# THEOREM M2: no temperature-one simulation of `T_N` at block size `2` once `N ≥ 2q + 1`

`MW17.m2`: for a temperature-one planar system `S` with `q = |S.tileSet|`, block size `m = 2`
and `N ≥ 2q + 1`, there is no `R` with `ProductionCore R (sameDimension 2) S (FlippedL.system N)`;
hence no `EquivalentProductions` (`m2_equivalentProductions`), and the conclusion of
`MW17.section6_blocker` holds at `m = 2` under `20 (q + 1) ≤ N` (`section6_blocker_m_two`).

Proof (cold audits A-M2-OPUS, A-M2-GPT; FABLE2/TURN-2 sec. 1 with the TURN-1 erratum).
1. Completeness at the `T_N` prefix with a column tile gives a producible `α` with block
   `(N + 1, 1)` occupied (`empty_undefined`).  Temperature one gives a simple positive-bond path
   from the seed to a tile of that block (`seed_path`: loop-erased binding-graph walk, trimmed
   after its last seed cell).  Its prefixes `σ ∪ H_{<t}` are producible (`replay_grow`), and the
   full path decodes every column `≤ N + 1` (clean mapping near block `(N + 1, 1)` plus D1).
2. For a column `k ∈ [2, N + 1]` let `t_k` be the activation index and `a` the first index with
   `x ≥ 2k`.  The halo before activation confines the path in block column `k` to block `(k, 0)`;
   the activation tile lies in block `(k, 0)`; `a ≥ 1` (the first tile has `x ≤ 3`).
3. `no_retreat` (the `2 × 2` lemma): every index in `[a, t_k]` has `x ≥ 2k`.  A westward exit
   uses the second west-edge cell, and a re-entry would need a third.
4. Hence `H_a .. H_{t_k}` is an entry at column `k` with datum `(type H_{a-1}, y(H_a))`
   (`entry_of_path`), and `card_le_of_entries` (CROSS + pigeonhole) gives `N ≤ 2q`.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v


theorem vec2_one (a b : ℤ) : (![a, b] : Pos) 1 = b := rfl





/-! ## Lists and labelled routes -/

section Lists







end Lists

section Routes



















/-! ## Prefixes of a route -/













end Routes

/-! ## The `2 × 2` non-retreat lemma -/





/-! ## Entries from a seed path -/

section Entry









end Entry

/-! ## THEOREM M2 and corollaries -/







end MW17









end

/- Original source header (imports hoisted; attribution retained):
import lemmas.Alive
import lemmas.ActivationRecord
-/
/- Source lemmas.Term; source SHA256 5863ef432e2c9b4038990146c1a1e79c4b1ae12ba5c2cfc4e6b090fecfc428ed -/
section
set_option autoImplicit false


/-!
# TERM2 and TERM1

* `Proofs.term2_no_low_terminal` (TERM2): a producible terminal simulator state has a tile at height
  `≥ h = 10m`.  Its image is a terminal producible `T_N` state (`terminal_sound`), which contains
  every cell of the flipped L (`terminal_full_all`), in particular `(N + 1, 10)`; that block
  decodes, so it is occupied (`empty_undefined`), and its cells have `y ≥ 10m`.
* `Proofs.term1_terminal_extension_low` (TERM1): a blocking `α` (no tile at height `h`, conflicting with
  every h-successful path) has a terminal extension `β` below `h`.  Take any terminal extension
  `β ⊇ α` (`exists_terminalExtension`).  The seed lies below `2m` (`seed_low`, clean mapping and
  seed normalisation).  If `β` had a tile at height `≥ h`, a simple positive route of `β`-tiles
  from a seed tile to it (`seed_path_in`), cut at its first tile of height `≥ h`, is an
  h-successful path (steps change `y` by at most one, so that tile has height exactly `h`);
  its tiles agree with `β ⊇ α`, so it does not conflict with `α`.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

/-! ## 1. Terminal `T_N` states contain the whole flipped L -/

namespace FlippedL

variable (N : ℕ)

theorem lval_north {n : ℕ} (hn : N + 1 ≤ n) : lval.{u} N n north = some (glue.{u} N (N + 1)) := by
  unfold lval
  rw [if_neg (by omega), if_neg (by omega)]
  by_cases h : n = N + 1
  · rw [if_pos h]
    simp [cornerTile]
  · rw [if_neg h]
    simp [columnTile]

theorem lval_south_succ {n : ℕ} (hn : N + 1 ≤ n) :
    lval.{u} N (n + 1) south = some (glue.{u} N (N + 1)) := by
  unfold lval
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp [columnTile]

/-- Consecutive cells of the flipped L are joined by a positive step. -/
theorem step_lval_all (n : ℕ) :
    PositiveRouteStep (system.{u} N).glue.interactionLaw (lpos N n, lval.{u} N n)
      (lpos N (n + 1), lval.{u} N (n + 1)) := by
  by_cases hn : n ≤ N
  · exact step_lval N hn
  · refine routeStep N south (glue.{u} N (N + 1)) ?_ (lval_south_succ N (by omega)) ?_
    · show Position.translate south.step (lpos N (n + 1)) = lpos N n
      apply pos_ext
      · simp only [Position.translate_apply, south_step_zero, zero_add]
        rcases lpos_coords N (n + 1) with ⟨a, _, _⟩ | ⟨_, b, _⟩
        · omega
        · rw [b]
          rcases lpos_coords N n with ⟨_, b', _⟩ | ⟨_, b', _⟩
          · rw [b']
            omega
          · rw [b']
      · simp only [Position.translate_apply, south_step_one]
        rcases lpos_coords N (n + 1) with ⟨a, _, _⟩ | ⟨_, _, c⟩
        · omega
        · rw [c]
          rcases lpos_coords N n with ⟨_, _, c'⟩ | ⟨_, _, c'⟩
          · rw [c']
            push_cast
            omega
          · rw [c']
            push_cast
            ring
    · rw [south_opposite]
      exact lval_north N (by omega)

/-- **A terminal producible `T_N` state contains every cell of the flipped L.** -/
theorem terminal_full_all {τ : (system.{u} N).State} (hτ : (system.{u} N).Producible τ)
    (hterm : (system.{u} N).Terminal τ) : ∀ n, τ.1 (lpos N n) ≠ none
  | 0 => terminal_full N hτ hterm 0 (Nat.zero_le _)
  | j + 1 => by
      intro hv
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (terminal_full_all hτ hterm j)
      obtain rfl := value_eq_lval N hτ ht
      have hatt := System.CanAttach.of_positiveRouteStep (system.{u} N) rfl τ
        (parent := (lpos N j, lval.{u} N j)) (child := (lpos N (j + 1), lval.{u} N (j + 1)))
        ht (lval_mem N (j + 1)) hv (step_lval_all N j)
      exact ((system.{u} N).terminal_iff_no_canAttach τ).mp hterm _ _ hatt

end FlippedL

/-! ## 2. Seed routes inside a producible state; the seed lies low -/

section Routes













end Routes

/-! ## 3. TERM2

The two headlines live in `MW17.Proofs` so that they can be compared by `type_of%` with the
stubs `MW17.term2_no_low_terminal` and `MW17.term1_terminal_extension_low` of `Theorems/`. -/

namespace Proofs



/-! ## 4. TERM1 -/



end Proofs

end MW17






end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.ShapeFacts
import lemmas.Term
import lemmas.Z3Zone
import lemmas.WholeSeedCage
-/
/- Source Lemmas.ShapeFactsOfEP; source SHA256 fa465d02443c0945eee8b4f658db4a66f3070fe51b6fe139c1bbb9b189463dd6 -/
section
set_option autoImplicit false


/-!
# `shapeFacts_of_equivalentProductions`

The frozen hypothesis `EquivalentProductions R _ S (FlippedL.system N)` yields the three consequences
packaged in `MW17.ShapeFacts`:
* `zone`: `MW17.zone_of_producible` (Z3, uses `hEP.clean` and `hEP.image_sound`);
* `seedCage`: `WholeSeedCage.core_whole_original_seed_support_cage` (uses `hEP.productionCore`);
* `terminalTop`: `hEP.terminal_sound`, `FlippedL.terminal_full_all` (the terminal `T_N` image
  contains the cell `(N+1, 10)`), and `empty_undefined` (the block of a represented cell is nonempty).
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

theorem shapeFacts_of_equivalentProductions {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N)) :
    ShapeFacts S N m where
  zone := fun α hα p hp => zone_of_producible S htemp N hN m R hEP α hα p hp
  seedCage := fun p hp =>
    WholeSeedCage.core_whole_original_seed_support_cage S N m R hEP.productionCore p hp
  terminalTop := fun β hβ hterm => by
    have hcore := hEP.productionCore
    obtain ⟨τ, hτ, hτterm, hτv⟩ := hEP.terminal_sound hβ hterm
    have hfull := FlippedL.terminal_full_all N hτ hτterm (N + 11)
    have hq : FlippedL.lpos N (N + 11) = ![(N : ℤ) + 1, 10] := by
      apply pos_ext
      · rcases FlippedL.lpos_coords N (N + 11) with ⟨a, _, _⟩ | ⟨_, b, _⟩
        · omega
        · rw [b]
          rfl
      · rcases FlippedL.lpos_coords N (N + 11) with ⟨a, _, _⟩ | ⟨_, _, c⟩
        · omega
        · rw [c, vec2_one]
          push_cast
          ring
    rw [hτv, hq] at hfull
    have hdec : R.decode (extract m β.1 ![(N : ℤ) + 1, 10]) ≠ none := by
      rw [Representation.represented_apply, SliceEmbedding.sameDimension_embed] at hfull
      simpa using hfull
    by_contra h
    rw [extract_eq_empty_of_not_occupiedBlock (show ¬ OccupiedBlock m β.1 ![(N : ℤ) + 1, 10] from h), empty_undefined hcore] at hdec
    exact hdec rfl

end MW17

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

theorem lowest_exists (n : ℕ) (c2 : ℤ) (h : ∃ j, Cross X n c2 j) :
    ∃ j, Lowest X Y n c2 j := by
  classical
  obtain ⟨j0, hj0n, hj0x⟩ := h
  have hs : ((Finset.range n).filter (fun j => X j + X (j + 1) = c2)).Nonempty :=
    ⟨j0, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj0n, hj0x⟩⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ (fun j => Y j + Y (j + 1)) hs
  obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
  exact ⟨j, ⟨Finset.mem_range.1 hj1, hj2⟩, fun k hk =>
    hmin k (Finset.mem_filter.2 ⟨Finset.mem_range.2 hk.1, hk.2⟩)⟩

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

theorem lowest_unique (n : ℕ) (hadj : Adj X Y n)
    (hinj : ∀ i j, i ≤ n → j ≤ n → X i = X j → Y i = Y j → i = j)
    (c : ℤ) (j j' : ℕ) (hj : Lowest X Y n (2 * c + 1) j) (hj' : Lowest X Y n (2 * c + 1) j') :
    j = j' := by
  by_contra hne
  have hv := lowest_vis X Y n hadj hinj c j hj
  exact hv.2.2 j' hj'.1.1 (Ne.symm hne)
    ⟨hj'.1.2.trans hj.1.2.symm, hj'.2 j hj.1⟩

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

/-- Two visible edges pointing the same way `eps` are ordered like their columns along `eps`. -/
theorem visible_order (n : ℕ) (hadj : Adj X Y n)
    (hinj : ∀ i j, i ≤ n → j ≤ n → X i = X j → Y i = Y j → i = j)
    (htop : ∀ k, k < n → Y k < Y n) (f f' : ℕ) (hf : Vis X Y n f) (hf' : Vis X Y n f')
    (hd : X (f + 1) - X f = X (f' + 1) - X f')
    (hcol : 0 < (X (f + 1) - X f) * ((X f' + X (f' + 1)) - (X f + X (f + 1)))) : f < f' := by
  have hne : X f + X (f + 1) ≠ X f' + X (f' + 1) := by
    intro h; rw [h, sub_self, mul_zero] at hcol; exact lt_irrefl 0 hcol
  rcases lt_trichotomy f f' with hlt | heq | hgt
  · exact hlt
  · exfalso; subst heq; exact hne rfl
  · exfalso
    have hk := key X Y f' f n hadj hinj htop hgt hf' hf (Ne.symm hne)
    have hdf := dir_pm X Y n hadj f hf
    rcases hdf with h | h <;> rw [h] at hk hcol <;> linarith

/-- Discrete intermediate value: a path from column `≤ c` to column `> c` crosses `2c+1`. -/
theorem cross_exists (n : ℕ) (hadj : Adj X Y n) (c : ℤ) (h0 : X 0 ≤ c) :
    ∀ k, k ≤ n → c < X k → ∃ j, j < k ∧ X j + X (j + 1) = 2 * c + 1 := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    intro hk h
    by_cases hc : X k ≤ c
    · refine ⟨k, by omega, ?_⟩
      rcases hadj k (by omega) with ⟨_, h1 | h1⟩ | ⟨h1, _⟩ <;> omega
    · obtain ⟨j, hj, hj2⟩ := ih (by omega) (by omega)
      exact ⟨j, by omega, hj2⟩

end MW17.RepKey

end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.ShapeFacts
import lemmas.RepKey
import lemmas.Z3Zone
import lemmas.WholeSeedCage
import Mathlib.Combinatorics.Pigeonhole
import Lemmas.Record
-/
/- Source lemmas.RepLemma58; source SHA256 f9e270ff6d9baacdbdf14142bd5c987e189f31a096b631dae51f4754f72d6ba1 -/
section
set_option autoImplicit false


/-!
# Lemma 5.8 (REP)

Coordinates of an h-successful path form a simple unit-step lattice path whose last point is
strictly highest, so `RepKey` applies: the lowest crossings of the columns beyond the visible
glue on `ℓ` (in its direction) come after it, point the same way and are ordered like their
columns.  Pigeonhole over `|S|(3m+1)+1` such columns gives two lowest crossings with equal
output glue at horizontal distance `≥ 3m`; Z3 puts both in the band `[-m, 2m-1]`.
-/

namespace MW17



namespace Rep58

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

theorem tl_cons_zero {Label : Type*} (c : PTile Label) (rest : List (PTile Label)) :
    tl (c :: rest) 0 = c := by
  simp [tl]

theorem tl_cons_succ {Label : Type*} (c : PTile Label) (rest : List (PTile Label)) (i : ℕ) :
    tl (c :: rest) (i + 1) = tl rest i := by
  simp [tl]

theorem tl_mem {Label : Type*} (P : List (PTile Label)) (k : ℕ) (hk : k < P.length) :
    tl P k ∈ P := by
  unfold tl
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem _

theorem nodup_of_inj {Label : Type*} : ∀ (P : List (PTile Label)),
    (∀ i j, i < P.length → j < P.length → ps P i = ps P j → i = j) → (P.map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | c :: rest, h => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, nodup_of_inj rest (fun i j hi hj hij => ?_)⟩
    · obtain ⟨a, ha, hac⟩ := List.mem_map.1 hmem
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
      have := h (i + 1) 0 (by simp; omega) (by simp) (by
        show (tl (c :: rest) (i + 1)).1 = (tl (c :: rest) 0).1
        rw [tl_cons_succ, tl_cons_zero, tl, List.getD_eq_getElem _ _ hi]
        exact hac)
      omega
    · have := h (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by
        show (tl (c :: rest) (i + 1)).1 = (tl (c :: rest) (j + 1)).1
        rw [tl_cons_succ, tl_cons_succ]
        exact hij)
      omega

theorem plp_of {Label : Type*} (law : Model.InteractionLaw (GluePort Label)) :
    ∀ (P : List (PTile Label)) (parent : PTile Label),
    (P ≠ [] → PositiveRouteStep law parent (tl P 0)) →
    (∀ i, i + 1 < P.length → PositiveRouteStep law (tl P i) (tl P (i + 1))) →
    PositiveLabeledPath law parent P
  | [], parent, _, _ => .nil parent
  | c :: rest, parent, h0, hs => by
    refine .cons ?_ (plp_of law rest c (fun hne => ?_) (fun i hi => ?_))
    · have := h0 (List.cons_ne_nil c rest)
      rwa [tl_cons_zero] at this
    · have hl : 0 < rest.length := List.length_pos_of_ne_nil hne
      have := hs 0 (by simp; omega)
      rwa [tl_cons_zero, tl_cons_succ] at this
    · have := hs (i + 1) (by simp; omega)
      rwa [tl_cons_succ, tl_cons_succ] at this

/-- Cast the unchanged wide-window hypothesis into integer arithmetic. -/
theorem cast_twenty_bound (c N : ℕ) (h : 20 * (c + 1) ≤ N) :
    (20 : ℤ) * ((c : ℤ) + 1) ≤ (N : ℤ) := by
  exact_mod_cast h

/-- The original wide sampling window lies strictly inside the horizontal zone. -/
theorem window_fits_in_simulation_zone (T N M A : ℤ)
    (hT : 0 ≤ T) (hM : 1 ≤ M) (hN : 20 * (T + 1) ≤ N)
    (hA : A = T * (3 * M + 1)) : 2 * A + 2 * M + 3 < N * M := by
  have hM0 : 0 ≤ M := by omega
  have h1 : 20 * (T + 1) * M ≤ N * M := mul_le_mul_of_nonneg_right hN hM0
  have h2 : T * 1 ≤ T * M := mul_le_mul_of_nonneg_left hM hT
  rw [hA]
  nlinarith

/-- Recover a source coordinate from its midpoint and signed unit step. -/
theorem twice_source_of_sum_and_step {x y eps c : ℤ}
    (hsum : x + y = c) (hstep : y - x = eps) : 2 * x + eps = c := by
  omega

/-- A sampled crossing source is in the original horizontal simulation zone. -/
theorem abscissa_in_simulation_zone
    {x c A M R eps : ℤ} (hM : 0 ≤ M) (heps : eps = 1 ∨ eps = -1)
    (hx : 2 * x + eps = 2 * c + 1) (hlo : 2 * M ≤ c)
    (hhi : c ≤ 2 * A + 2 * M + 2) (hbig : 2 * A + 2 * M + 3 < R) :
    0 ≤ x ∧ x < R := by
  rcases heps with rfl | rfl <;> constructor <;> omega

/-- Two ordinates in the same height band differ by at most three block widths. -/
theorem abs_sub_le_three_mul_of_band (a b m : ℤ)
    (ha : -m ≤ a ∧ a ≤ 2 * m - 1) (hb : -m ≤ b ∧ b ≤ 2 * m - 1) :
    |b - a| ≤ 3 * m := by
  rw [abs_le]
  constructor <;> omega

theorem lemma_5_8_window_proof.{w} {Label : Type w} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (P : List (PTile Label)) (hP : HSuccessful S m P)
    (s : Side) (hvis : VisibleOnEllIn S m P s) :
    ∃ i j, Lemma58Pair S m P s i j ∧ InWindow S m P s i ∧ InWindow S m P s j := by
  classical
  obtain ⟨⟨⟨hstepP, hinjP⟩, hne, hvac, ⟨q, t, hq, hqi⟩, hinv⟩, hH⟩ := hP
  have hqi' := hqi
  obtain ⟨n, hlen⟩ : ∃ n, P.length = n + 1 :=
    ⟨P.length - 1, by have := List.length_pos_of_ne_nil hne; omega⟩
  have hm : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast m.pos
  -- unit steps
  have hadj : RepKey.Adj (fun k => ps P k 0) (fun k => ps P k 1) n := by
    intro j hj
    obtain ⟨e, he, -⟩ := hstepP j (by omega)
    have he' : Position.translate e.step (ps P (j + 1)) = ps P j := he
    have h0 := congrFun he' 0
    have h1 := congrFun he' 1
    simp only [Position.translate_apply] at h0 h1
    dsimp only
    rcases dir_cases e with rfl | rfl | rfl | rfl <;>
      simp only [east_step_zero, east_step_one, west_step_zero, west_step_one, north_step_zero,
        north_step_one, south_step_zero, south_step_one] at h0 h1 <;> omega
  have hinj : ∀ i j, i ≤ n → j ≤ n → (fun k => ps P k 0) i = (fun k => ps P k 0) j →
      (fun k => ps P k 1) i = (fun k => ps P k 1) j → i = j := by
    intro i j hi hj h0 h1
    exact hinjP i j (by omega) (by omega) (pos_ext h0 h1)
  -- seed cage and first tile
  have hqs : q ∈ S.seed.support := by
    show S.seed q ≠ none
    have : S.seed q = some t := hq
    rw [this]
    exact Option.some_ne_none t
  have hcage := hEP.cage q hqs
  simp only [scaleInt] at hcage
  obtain ⟨e0, he0, -⟩ := hqi
  have he0' : Position.translate e0.step (ps P 0) = q := he0
  have hq0 := congrFun he0' 0
  have hq1 := congrFun he0' 1
  simp only [Position.translate_apply] at hq0 hq1
  have hP0 : ps P 0 0 ≤ q 0 + 1 ∧ ps P 0 1 ≤ q 1 + 1 := by
    rcases dir_cases e0 with rfl | rfl | rfl | rfl <;>
      simp only [east_step_zero, east_step_one, west_step_zero, west_step_one, north_step_zero,
        north_step_one, south_step_zero, south_step_one] at hq0 hq1 <;> omega
  -- heights
  have hYn : ps P n 1 = hHeight m := (hH n (by omega)).2 (by omega)
  have hYne : ∀ k, k < n → ps P k 1 ≠ hHeight m := fun k hk h => by
    have := (hH k (by omega)).1 h
    omega
  have hlow : ∀ k, k < n → ps P k 1 < hHeight m := by
    intro k
    induction k with
    | zero =>
      intro _
      unfold hHeight
      omega
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hYne (k + 1) hk
      have h3 := hadj k (by omega)
      dsimp only at h3
      omega
  have htop : ∀ k, k < n → (fun k => ps P k 1) k < (fun k => ps P k 1) n := by
    intro k hk
    dsimp only
    rw [hYn]
    exact hlow k hk
  -- producibility and the zone
  have hnd : (P.map Prod.fst).Nodup := nodup_of_inj P (fun i j hi hj h => hinjP i j hi hj h)
  have hchain : PositiveLabeledPath S.glue.interactionLaw (q, t) P :=
    plp_of S.glue.interactionLaw P (q, t) (fun _ => hqi') (fun i hi => hstepP i hi)
  obtain ⟨F, hF, hFP, -⟩ :=
    S.replayPositivePath htemp S.seedState (q, t) P hq hchain hnd hinv hvac
  have hzone : ∀ k, k ≤ n → ps P k ∈ simulationZone m N := by
    intro k hk
    have hmem : tl P k ∈ P := tl_mem P k (by omega)
    apply hEP.zone_mem F (System.FiniteProduces.toProduces S hF)
    show F.1 (tl P k).1 ≠ none
    rw [hFP _ hmem]
    exact Option.some_ne_none _
  have hband : ∀ k, k ≤ n → 0 ≤ ps P k 0 → ps P k 0 < (N : ℤ) * (m : ℤ) →
      -(m : ℤ) ≤ ps P k 1 ∧ ps P k 1 ≤ 2 * (m : ℤ) - 1 := by
    intro k hk h0 h1
    have hz := hzone k hk
    simp only [simulationZone, Set.mem_setOf_eq] at hz
    rcases hz with ⟨-, -, c, d⟩ | ⟨a, b, -, -⟩ | ⟨a, -, -⟩
    · exact ⟨c, d⟩
    · omega
    · omega
  have hXn : (N : ℤ) * (m : ℤ) ≤ ps P n 0 := by
    have hz := hzone n le_rfl
    simp only [simulationZone, Set.mem_setOf_eq] at hz
    unfold hHeight at hYn
    rcases hz with ⟨-, -, -, d⟩ | ⟨-, -, -, d⟩ | ⟨a, -, -⟩
    · omega
    · omega
    · exact a
  -- constants
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = (S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hbig : 2 * A + 2 * (m : ℤ) + 3 < (N : ℤ) * (m : ℤ) :=
    window_fits_in_simulation_zone _ _ _ _ (Int.natCast_nonneg _) hm
      (cast_twenty_bound _ _ hN) hA
  have hell : ell2 S m = 2 * (A + 2 * (m : ℤ) + 1) + 1 := by
    unfold ell2
    rw [hA]
    ring
  obtain ⟨eps, heps_def⟩ : ∃ e : ℤ, s.dir.step 0 = e := ⟨_, rfl⟩
  have heps : eps = 1 ∨ eps = -1 := by
    rw [← heps_def]
    cases s <;> simp [Side.dir]
  have hstep1 : s.dir.step 1 = 0 := by cases s <;> simp [Side.dir]
  -- the visible glue on ℓ
  obtain ⟨v, ⟨hvg, hvx, hvlow⟩, hvo⟩ := hvis
  have hvn : v < n := by unfold HasGlue at hvg; omega
  have hvdir : ps P (v + 1) 0 = ps P v 0 + eps ∧ ps P (v + 1) 1 = ps P v 1 := by
    have h := hvo.2
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Position.translate_apply, heps_def, hstep1] at h0 h1
    constructor <;> omega
  have lowest_of_glueOn : ∀ w, VisibleGlueOn P (ell2 S m) w →
      RepKey.Lowest (fun k => ps P k 0) (fun k => ps P k 1) n
        (2 * (A + 2 * (m : ℤ) + 1) + 1) w := by
    intro w ⟨hwg, hwx, hwlow⟩
    have hwx' : ps P w 0 + ps P (w + 1) 0 = ell2 S m := hwx
    refine ⟨⟨by unfold HasGlue at hwg; omega, by dsimp only; rw [hwx', hell]⟩, ?_⟩
    intro k ⟨hk, hkx⟩
    dsimp only at hkx ⊢
    by_cases hkw : k = w
    · subst hkw; exact le_rfl
    · have := hwlow k (by unfold HasGlue; omega) hkw (by
        show ps P k 0 + ps P (k + 1) 0 = ell2 S m
        rw [hkx, hell])
      exact not_lt.1 this
  have hvL := lowest_of_glueOn v ⟨hvg, hvx, hvlow⟩
  have hvV := RepKey.lowest_vis _ _ n hadj hinj _ v hvL
  -- columns beyond ℓ in direction eps
  have hX0 : ps P 0 0 ≤ 2 * (m : ℤ) := by have := hcage.2.1; omega
  set C0 : ℕ := S.tileSet.card * (3 * (m : ℕ) + 1) + 1 with hC0
  have hC0z : ((C0 : ℕ) : ℤ) = A + 1 := by rw [hC0, hA]; push_cast; ring
  have hcol_range : ∀ tt ∈ Finset.range C0,
      2 * (m : ℤ) ≤ A + 2 * (m : ℤ) + 1 + eps * ((tt : ℤ) + 1) ∧
      A + 2 * (m : ℤ) + 1 + eps * ((tt : ℤ) + 1) ≤ 2 * A + 2 * (m : ℤ) + 2 := by
    intro tt htt
    have h1 : (tt : ℤ) + 1 ≤ ((C0 : ℕ) : ℤ) := by
      have := Finset.mem_range.1 htt
      exact_mod_cast this
    rw [hC0z] at h1
    rcases heps with rfl | rfl <;> constructor <;> omega
  have hexists : ∀ tt ∈ Finset.range C0, ∃ f, RepKey.Lowest (fun k => ps P k 0)
      (fun k => ps P k 1) n (2 * (A + 2 * (m : ℤ) + 1 + eps * ((tt : ℤ) + 1)) + 1) f := by
    intro tt htt
    obtain ⟨hlo, hhi⟩ := hcol_range tt htt
    apply RepKey.lowest_exists
    obtain ⟨j, hj, hjx⟩ := RepKey.cross_exists (fun k => ps P k 0) (fun k => ps P k 1) n hadj
      (A + 2 * (m : ℤ) + 1 + eps * ((tt : ℤ) + 1)) (by dsimp only; omega) n le_rfl
      (by dsimp only; omega)
    exact ⟨j, hj, hjx⟩
  choose! f hf using hexists
  have hfV : ∀ tt ∈ Finset.range C0, RepKey.Vis (fun k => ps P k 0) (fun k => ps P k 1) n (f tt) :=
    fun tt htt => RepKey.lowest_vis _ _ n hadj hinj _ (f tt) (hf tt htt)
  have hfx : ∀ tt ∈ Finset.range C0, ps P (f tt) 0 + ps P (f tt + 1) 0 =
      2 * (A + 2 * (m : ℤ) + 1 + eps * ((tt : ℤ) + 1)) + 1 := fun tt htt => (hf tt htt).1.2
  have hafter : ∀ tt ∈ Finset.range C0, v < f tt ∧ ps P (f tt + 1) 0 - ps P (f tt) 0 = eps := by
    intro tt htt
    have h := RepKey.after_visible (fun k => ps P k 0) (fun k => ps P k 1) n hadj hinj htop v
      (f tt) hvV (hfV tt htt) (by
        dsimp only
        rw [hfx tt htt]
        have hvx2 : ps P v 0 + ps P (v + 1) 0 = 2 * (A + 2 * (m : ℤ) + 1) + 1 := hvL.1.2
        rw [hvx2]
        have e1 : ps P (v + 1) 0 - ps P v 0 = eps := by omega
        rw [e1]
        rcases heps with rfl | rfl <;> omega)
    dsimp only at h
    exact ⟨h.1, by omega⟩
  -- pigeonhole on the output glue
  have hmaps : ∀ a ∈ Finset.range C0,
      ty P (f a) s.dir ∈ S.tileSet.image (fun τ => τ s.dir) := by
    intro a ha
    have hfn := (hf a ha).1.1
    exact Finset.mem_image.2 ⟨ty P (f a), hinv _ (tl_mem P (f a) (by omega)), rfl⟩
  have hcard : (S.tileSet.image (fun τ => τ s.dir)).card * (3 * (m : ℕ)) <
      (Finset.range C0).card := by
    rw [Finset.card_range]
    have h1 := Nat.mul_le_mul_right (3 * (m : ℕ))
      (Finset.card_image_le (s := S.tileSet) (f := fun τ => τ s.dir))
    have h2 : S.tileSet.card * (3 * (m : ℕ)) ≤ S.tileSet.card * (3 * (m : ℕ) + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard
  have hy' : 3 * (m : ℕ) <
      ((Finset.range C0).filter (fun x => ty P (f x) s.dir = y)).card := hy
  obtain ⟨t1, ht1, hmin⟩ := Finset.exists_min_image
    ((Finset.range C0).filter (fun x => ty P (f x) s.dir = y)) id
    (Finset.card_pos.1 (by omega))
  obtain ⟨t2, ht2, hmax⟩ := Finset.exists_max_image
    ((Finset.range C0).filter (fun x => ty P (f x) s.dir = y)) id
    (Finset.card_pos.1 (by omega))
  have hsub : ((Finset.range C0).filter (fun x => ty P (f x) s.dir = y)) ⊆
      Finset.Icc t1 t2 := fun x hx => Finset.mem_Icc.2 ⟨hmin x hx, hmax x hx⟩
  have hcc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcc
  have hgap : 3 * (m : ℕ) ≤ t2 - t1 := by omega
  obtain ⟨ht1r, ht1y⟩ := Finset.mem_filter.1 ht1
  obtain ⟨ht2r, ht2y⟩ := Finset.mem_filter.1 ht2
  have hm3 : 3 ≤ 3 * (m : ℕ) := by have := m.pos; omega
  have ht12 : t1 < t2 := by omega
  have hgapz : 3 * (m : ℤ) ≤ (t2 : ℤ) - (t1 : ℤ) := by
    have : ((3 * (m : ℕ) : ℕ) : ℤ) ≤ ((t2 - t1 : ℕ) : ℤ) := by exact_mod_cast hgap
    push_cast [Nat.cast_sub ht12.le] at this
    exact this
  -- the pair
  obtain ⟨hv1, hd1⟩ := hafter t1 ht1r
  obtain ⟨hv2, hd2⟩ := hafter t2 ht2r
  have hx1 := hfx t1 ht1r
  have hx2 := hfx t2 ht2r
  have hij : f t1 < f t2 := by
    apply RepKey.visible_order (fun k => ps P k 0) (fun k => ps P k 1) n hadj hinj htop
      (f t1) (f t2) (hfV t1 ht1r) (hfV t2 ht2r)
    · omega
    · rw [hd1, hx1, hx2]
      rcases heps with rfl | rfl <;> omega
  have hfn1 := (hf t1 ht1r).1.1
  have hfn2 := (hf t2 ht2r).1.1
  have hr1 := hcol_range t1 ht1r
  have hr2 := hcol_range t2 ht2r
  -- abscissae of the two tiles
  have hxi : 2 * ps P (f t1) 0 + eps = 2 * (A + 2 * (m : ℤ) + 1 + eps * ((t1 : ℤ) + 1)) + 1 :=
    twice_source_of_sum_and_step hx1 hd1
  have hxj : 2 * ps P (f t2) 0 + eps = 2 * (A + 2 * (m : ℤ) + 1 + eps * ((t2 : ℤ) + 1)) + 1 :=
    twice_source_of_sum_and_step hx2 hd2
  have hm0 : (0 : ℤ) ≤ (m : ℤ) := le_trans (by omega) hm
  have hxi_lo : 0 ≤ ps P (f t1) 0 ∧ ps P (f t1) 0 < (N : ℤ) * (m : ℤ) :=
    abscissa_in_simulation_zone hm0 heps hxi hr1.1 hr1.2 hbig
  have hxj_lo : 0 ≤ ps P (f t2) 0 ∧ ps P (f t2) 0 < (N : ℤ) * (m : ℤ) :=
    abscissa_in_simulation_zone hm0 heps hxj hr2.1 hr2.2 hbig
  have hbi := hband (f t1) (by omega) hxi_lo.1 hxi_lo.2
  have hbj := hband (f t2) (by omega) hxj_lo.1 hxj_lo.2
  -- visibility and output direction in MW17 form
  have visible_of : ∀ k, RepKey.Vis (fun k => ps P k 0) (fun k => ps P k 1) n k → Visible P k := by
    intro k hk
    obtain ⟨hkn, hky, hkv⟩ := hk
    refine ⟨by unfold HasGlue; omega, hky, fun j hj hjk => ?_⟩
    unfold HasGlue at hj
    exact hkv j (by omega) hjk
  have outdir_of : ∀ k, k < n → ps P (k + 1) 0 - ps P k 0 = eps →
      ps P (k + 1) 1 = ps P k 1 → OutputDir P k s.dir := by
    intro k hk h0 h1
    refine ⟨by unfold HasGlue; omega, pos_ext ?_ ?_⟩
    · simp only [Position.translate_apply, heps_def]; omega
    · simp only [Position.translate_apply, hstep1]; omega
  have hvisi := hfV t1 ht1r
  have hvisj := hfV t2 ht2r
  have hVi : VSide P s (f t1) := ⟨visible_of _ hvisi, outdir_of _ hfn1 hd1 hvisi.2.1⟩
  have hVj : VSide P s (f t2) := ⟨visible_of _ hvisj, outdir_of _ hfn2 hd2 hvisj.2.1⟩
  have hwin : ∀ tt ∈ Finset.range C0, InWindow S m P s (f tt) := by
    intro tt htt
    have hx := hfx tt htt
    have hb : (tt : ℤ) + 1 ≤ A + 1 := by
      have h1 : (tt : ℤ) + 1 ≤ ((C0 : ℕ) : ℤ) := by
        have := Finset.mem_range.1 htt
        exact_mod_cast this
      rw [hC0z] at h1
      exact h1
    have hnn : (0 : ℤ) ≤ (tt : ℤ) := by positivity
    have hmid0 : mid2 P (f tt) 0 = ps P (f tt) 0 + ps P (f tt + 1) 0 := rfl
    have hmid : mid2 P (f tt) 0 = ell2 S m + 2 * eps * ((tt : ℤ) + 1) := by
      rw [hmid0, hx, hell]
      ring
    cases s
    · simp only [Side.dir, east_step_zero] at heps_def
      subst heps_def
      show _ ∧ _
      rw [← hA]
      constructor <;> omega
    · simp only [Side.dir, west_step_zero] at heps_def
      subst heps_def
      show _ ∧ _
      rw [← hA]
      constructor <;> omega
  refine ⟨f t1, f t2, ⟨hij, by unfold HasGlue; omega, ?_, ?_, hVi, hVj,
    ⟨s.dir, s.dir, hVi.2, hVj.2, ht1y.trans ht2y.symm⟩, ?_⟩, hwin t1 ht1r, hwin t2 ht2r⟩
  · intro w hw
    have hwL := lowest_of_glueOn w hw
    have := RepKey.lowest_unique _ _ n hadj hinj _ w v hwL hvL
    omega
  · cases s
    · simp only [Side.dir, east_step_zero] at heps_def
      subst heps_def
      dsimp only
      rw [hell]
      constructor <;> omega
    · simp only [Side.dir, west_step_zero] at heps_def
      subst heps_def
      dsimp only
      rw [hell]
      constructor <;> omega
  · exact abs_sub_le_three_mul_of_band _ _ _ hbi hbj



/-- S17(c): every line at doubled abscissa `≥ 4m+1` clears the seed. -/
theorem seedClearOf_of_ge.{w} {Label : Type w} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (x2 : ℤ) (hx : 4 * (m : ℤ) + 1 ≤ x2) : SeedClearOf S x2 := by
  classical
  intro q hq
  have hcage := hEP.cage q hq
  simp only [scaleInt] at hcage
  have h1 := hcage.2.1
  constructor <;> omega

end Rep58
end MW17

end

open Tile Tile.ATAM Tile.Geometry Tile.Blocks MW17

theorem solution.{u, v} : MW17.P2MStage1Draft.node_A.{u, v} := by
  refine ⟨?_, ?_, ?_⟩
  · intro Label inst S htemp N hN m R hEP
    have h := MW17.shapeFacts_of_equivalentProductions S htemp N hN m R hEP
    exact ⟨h.zone, h.seedCage, h.terminalTop⟩
  · intro Label inst S N m hZ hC hTop
    exact MW17.SeedBelow.seed_lt_hHeight S N m ⟨hZ, hC, hTop⟩
  · intro Label inst S htemp N hN m hZ hC hTop
    have h : MW17.ShapeFacts S N m := ⟨hZ, hC, hTop⟩
    exact ⟨MW17.F9.pu_finite_instance S htemp N hN m h,
      MW17.Rep58.lemma_5_8_window_proof S htemp N hN m h,
      MW17.Rep58.seedClearOf_of_ge S htemp N hN m h⟩
