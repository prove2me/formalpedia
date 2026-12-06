-- Prove2me | solution 1 for MW17.lemma_5_10_fullvis_without_threshold
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-21T22:35:01.140722+00:00
-- url     : https://prove2.me/submissions/37cc820c-364c-4c10-b86f-d26d0ee14f81

import Definitions.hex_6a.hex_1e.Def_MW17_shape
import Definitions.hex_e1.hex_e8.Def_MW17_defs
import Definitions.hex_a9.hex_f0.Def_Tile_Simulation_Dynamics_r3
import Definitions.hex_c9.hex_3e.Def_Tile_Simulation_CleanConfinement_r3
import Definitions.hex_e4.hex_ed.Def_Tile_ATAM_Replay_r3
import Definitions.hex_70.hex_d2.Def_Tile_Simulation_IntrinsicUniversality_r3
import Definitions.hex_7d.hex_7b.Def_Tile_ATAM_System_r3
import Definitions.hex_be.hex_0a.Def_Tile_Geometry_Grid_r3
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Definitions.hex_31.hex_2f.Def_Tile_ATAM_Terminal_r3
import Definitions.hex_ad.hex_ef.Def_Tile_Simulation_Productions_r3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_ce.hex_9b.Def_Tile_ATAM_SingletonRoot_r3
import Definitions.hex_5d.hex_07.Def_Tile_ATAM_Transitivity_r3
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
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

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Lemmas.ShapeFacts -/

section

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

/- Tile.Geometry.Planar.Turn -/

section

namespace Tile

namespace Geometry

namespace Planar

/-- `+x`. -/
def east : Direction 2 := ⟨0, .positive⟩

/-- `-x`. -/
def west : Direction 2 := ⟨0, .negative⟩

/-- `+y`. -/
def north : Direction 2 := ⟨1, .positive⟩

/-- `-y`. -/
def south : Direction 2 := ⟨1, .negative⟩

theorem direction_cases (e : Direction 2) : e = east ∨ e = west ∨ e = north ∨ e = south := by
  obtain ⟨a, s⟩ := e
  fin_cases a <;> cases s <;> simp [east, west, north, south]

/-- The counterclockwise quarter turn: `east ↦ north ↦ west ↦ south ↦ east`. -/
def turnLeft (e : Direction 2) : Direction 2 :=
  if e.axis = 0 then ⟨1, e.sign⟩ else ⟨0, e.sign.opposite⟩

/-- The clockwise quarter turn: `east ↦ south ↦ west ↦ north ↦ east`. -/
def turnRight (e : Direction 2) : Direction 2 :=
  if e.axis = 0 then ⟨1, e.sign.opposite⟩ else ⟨0, e.sign⟩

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

end Planar

end Geometry

end Tile

end

/- Tile.Witness.FlippedL.Table -/

section

namespace Tile

namespace Witness

namespace FlippedL

open ATAM Geometry

open Geometry.Planar (east west north south)

universe u

/-- The universe-lifted label type: `g_k = k` for `k ≤ N`, `u = N+1`. -/
abbrev Label (N : ℕ) : Type u := ULift.{u} (Fin (N + 2))

/-- The vertical label `u`. -/
def uLabel (N : ℕ) : Label.{u} N := ULift.up (Fin.last (N + 1))

/-- Cartesian notation for the planar lattice. -/
def point (x y : ℤ) : Position 2 := fun i => Fin.cases x (fun _ => y) i

@[simp] theorem point_zero (x y : ℤ) : point x y 0 = x := rfl

@[simp] theorem point_one (x y : ℤ) : point x y 1 = y := rfl

@[simp]
theorem point_eq_point {x y x' y' : ℤ} :
    point x y = point x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
theorem translate_point (dx dy x y : ℤ) :
    Position.translate (point dx dy) (point x y) = point (dx + x) (dy + y) := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem east_opposite : east.opposite = west := rfl

@[simp] theorem west_opposite : west.opposite = east := rfl

@[simp] theorem north_opposite : north.opposite = south := rfl

@[simp] theorem south_opposite : south.opposite = north := rfl

/-- A fixed-orientation planar tile from its north, east, south and west ports. -/
def mkTile {P : Type*} (n e s w : P) : TileType 2 P := fun dir =>
  if dir.axis = 0 then
    match dir.sign with
    | AxisSign.negative => w
    | AxisSign.positive => e
  else
    match dir.sign with
    | AxisSign.negative => s
    | AxisSign.positive => n

/-- East port of rank `r`: `g_r` for `r ≤ N`, else null. -/
def eastPort (N r : ℕ) : GluePort (Label.{u} N) :=
  if h : r ≤ N then some (ULift.up ⟨r, by omega⟩) else none

/-- West port of rank `r`: `g_{r-1}` for `1 ≤ r ≤ N+1`, else null. -/
def westPort (N r : ℕ) : GluePort (Label.{u} N) :=
  if h : 1 ≤ r ∧ r ≤ N + 1 then some (ULift.up ⟨r - 1, by omega⟩) else none

/-- North port of rank `r`: `u` for `r ≥ N+1`, else null. -/
def northPort (N r : ℕ) : GluePort (Label.{u} N) :=
  if N + 1 ≤ r then some (uLabel N) else none

/-- South port of rank `r`: `u` for `r ≥ N+2`, else null. -/
def southPort (N r : ℕ) : GluePort (Label.{u} N) :=
  if N + 2 ≤ r then some (uLabel N) else none

/-- The type of rank `r`: seed (`0`), `H_{r-1}` (`1 ≤ r ≤ N`), corner (`N+1`),
vertical (`≥ N+2`). -/
def typeAt (N r : ℕ) : TileType 2 (GluePort (Label.{u} N)) :=
  mkTile (northPort N r) (eastPort N r) (southPort N r) (westPort N r)

@[simp] theorem typeAt_east (N r : ℕ) : typeAt.{u} N r east = eastPort N r := rfl

@[simp] theorem typeAt_west (N r : ℕ) : typeAt.{u} N r west = westPort N r := rfl

@[simp] theorem typeAt_north (N r : ℕ) : typeAt.{u} N r north = northPort N r := rfl

@[simp] theorem typeAt_south (N r : ℕ) : typeAt.{u} N r south = southPort N r := rfl

end FlippedL

end Witness

end Tile

end

/- Tile.ATAM.Paths.Typed -/

section

namespace Tile

namespace ATAM

namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*}

/-- A typed node: a lattice position and an actual tile type. -/
abbrev Node (d : ℕ) (PortState : Type*) := Position d × TileType d PortState

/-- Translate the position of a node, keeping its tile type. -/
def Node.translate (v : Position d) (n : Node d PortState) : Node d PortState :=
  (Position.translate v n.1, n.2)

@[simp]
theorem Node.translate_fst (v : Position d) (n : Node d PortState) :
    (n.translate v).1 = Position.translate v n.1 := rfl

@[simp]
theorem Node.translate_snd (v : Position d) (n : Node d PortState) :
    (n.translate v).2 = n.2 := rfl

/-- A finite typed word.  It may be empty. -/
abbrev TypedWord (d : ℕ) (PortState : Type*) := List (Node d PortState)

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

namespace Example

/-- A one-port interaction law of strength one. -/
def unitLaw : Model.InteractionLaw Unit := ⟨fun _ _ => 1, fun _ _ => rfl⟩

/-- The unique tile type over `Unit` ports. -/
def unitTile : TileType 2 Unit := fun _ => ()

end Example

end Paths

end ATAM

end Tile

end

/- Tile.ATAM.Paths.Anchored -/

section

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

namespace RayAnchored

variable {S : System d Label} {α : S.State} {parent : Node d (GluePort Label)}
  {r : TypedRay d S.glue.interactionLaw}

end RayAnchored

namespace Example

end Example

end Paths

end ATAM

end Tile

end

/- Tile.Geometry.Planar.Lattice -/

section

namespace Tile

namespace Geometry

namespace Planar

/-- A point of the common planar microgrid (plan D9: tile `(x, y)` at `(4x, 4y)`). -/
abbrev Point := ℤ × ℤ

namespace Point

/-- The coordinates of a planar tile position, read as a microgrid point at scale one. -/
def ofPosition (p : Position 2) : Point := (p 0, p 1)

@[simp] theorem ofPosition_fst (p : Position 2) : (ofPosition p).1 = p 0 := rfl

@[simp] theorem ofPosition_snd (p : Position 2) : (ofPosition p).2 = p 1 := rfl

end Point

/-- Nearest-neighbour unit step of the microgrid, written coordinatewise. -/
def UnitStep (p q : Point) : Prop :=
  (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
    (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 - 1)

instance (p q : Point) : Decidable (UnitStep p q) := by
  unfold UnitStep; infer_instance

namespace UnitStep

end UnitStep

/-- A tile direction as a unit microgrid vector. -/
def stepVector (e : Direction 2) : Point := Point.ofPosition e.step

theorem stepVector_cases (e : Direction 2) :
    stepVector e = (1, 0) ∨ stepVector e = (-1, 0) ∨
      stepVector e = (0, 1) ∨ stepVector e = (0, -1) := by
  obtain ⟨axis, sign⟩ := e
  fin_cases axis <;> cases sign <;>
    simp [stepVector, Point.ofPosition, Direction.step, AxisSign.coefficient, Pi.single_apply]

theorem unitStep_add_stepVector (x : Point) (e : Direction 2) :
    UnitStep x (x + stepVector e) := by
  obtain ⟨a, b⟩ := x
  rcases stepVector_cases e with h | h | h | h <;> simp [UnitStep, h] <;> omega

/-- **Incidence adapter.** Microgrid unit steps between scale-one images are exactly the
project's grid adjacency of tile positions. -/
theorem unitStep_ofPosition_iff {p q : Position 2} :
    UnitStep (Point.ofPosition p) (Point.ofPosition q) ↔ Adjacent p q := by
  constructor
  · intro h
    have mk : ∀ e : Direction 2, q 0 = p 0 + e.step 0 → q 1 = p 1 + e.step 1 →
        Adjacent p q := by
      intro e h0 h1
      refine ⟨e, ?_⟩
      funext i
      fin_cases i
      · simpa [Position.translate, add_comm] using h0
      · simpa [Position.translate, add_comm] using h1
    simp only [UnitStep, Point.ofPosition_fst, Point.ofPosition_snd] at h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact mk ⟨0, .positive⟩ (by simp [h0, Direction.step, AxisSign.coefficient])
        (by simp [h1, Direction.step])
    · exact mk ⟨0, .negative⟩ (by simp [h0, Direction.step, AxisSign.coefficient, sub_eq_add_neg])
        (by simp [h1, Direction.step])
    · exact mk ⟨1, .positive⟩ (by simp [h0, Direction.step])
        (by simp [h1, Direction.step, AxisSign.coefficient])
    · exact mk ⟨1, .negative⟩ (by simp [h0, Direction.step])
        (by simp [h1, Direction.step, AxisSign.coefficient, sub_eq_add_neg])
  · rintro ⟨e, rfl⟩
    have h := unitStep_add_stepVector (Point.ofPosition p) e
    have heq : Point.ofPosition (Position.translate e.step p) =
        Point.ofPosition p + stepVector e := by
      simp [Point.ofPosition, stepVector, Position.translate, add_comm]
    rw [heq]
    exact h

/-- Tile position `(x, y)` on the 4× microgrid: `(4x, 4y)`. -/
def scale4Position (p : Position 2) : Point := (4 * p 0, 4 * p 1)

/-- Midpoint of the microgrid images of two tile positions; for an east bond
`(x, y)`–`(x + 1, y)` it is `(4x + 2, 4y)`. -/
def scale4Midpoint (p q : Position 2) : Point := (2 * (p 0 + q 0), 2 * (p 1 + q 1))

end Planar

end Geometry

end Tile

end

/- Tile.Geometry.Planar.CycleParity -/

section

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

/-- A dual cell `(a, b)`: the unit square with centre `(a + 1/2, b + 1/2)`. -/
abbrev Cell := ℤ × ℤ

/-- The dual cell above. -/
def Cell.north (c : Cell) : Cell := (c.1, c.2 + 1)

/-- The dual cell to the right. -/
def Cell.east (c : Cell) : Cell := (c.1 + 1, c.2)

/-- The primal edge separating `c` from `c.north`. -/
def Cell.northEdge (c : Cell) : UnitEdge := .horizontal (c.1, c.2 + 1)

/-- The primal edge separating `c` from `c.east`. -/
def Cell.eastEdge (c : Cell) : UnitEdge := .vertical (c.1 + 1, c.2)

/-- The step `p → q` crosses the downward ray from the centre of the dual cell `c`. -/
def RayCross (c : Cell) (p q : Point) : Prop :=
  p.2 = q.2 ∧ p.2 ≤ c.2 ∧ ((p.1 = c.1 ∧ q.1 = c.1 + 1) ∨ (p.1 = c.1 + 1 ∧ q.1 = c.1))

instance (c : Cell) (p q : Point) : Decidable (RayCross c p q) := by
  unfold RayCross; infer_instance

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

/-- A finite closed nearest-neighbour walk `vertex 0, …, vertex length = vertex 0`.
Values of `vertex` beyond `length` are irrelevant. -/
structure ClosedWalk where
  length : ℕ
  vertex : ℕ → Point
  step : ∀ i < length, UnitStep (vertex i) (vertex (i + 1))
  closed : vertex length = vertex 0

namespace ClosedWalk

variable (w : ClosedWalk)

/-- The walk visits a lattice point. -/
def Visits (p : Point) : Prop := ∃ i ≤ w.length, w.vertex i = p

/-- Sum over the steps of the walk of a per-step value. -/
def stepSum (F : Point → Point → ZMod 2) : ZMod 2 :=
  ∑ i ∈ range w.length, F (w.vertex i) (w.vertex (i + 1))

/-- Traversal multiplicity of an edge: the number of steps along it, either direction. -/
def multiplicity (e : UnitEdge) : ℕ :=
  #{i ∈ range w.length | e.Traverses (w.vertex i) (w.vertex (i + 1))}

/-- Plain membership of an edge in the walk (traversed at least once). -/
def OnWalk (e : UnitEdge) : Prop := ∃ i < w.length, e.Traverses (w.vertex i) (w.vertex (i + 1))

/-- Crossings, with multiplicity, of the downward ray from the centre of `c`. -/
def crossingCount (c : Cell) : ℕ :=
  #{i ∈ range w.length | RayCross c (w.vertex i) (w.vertex (i + 1))}

/-- The GEO1 dual-cell parity `π(c)`. -/
def parity (c : Cell) : ZMod 2 := (w.crossingCount c : ZMod 2)

/-- Parity attached to a lattice point: that of the dual cell to its upper right. -/
def vertexParity (p : Point) : ZMod 2 := w.parity p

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

section CellValues

variable (a b : ℤ)

end CellValues

namespace ClosedWalk

variable (w : ClosedWalk)

end ClosedWalk

end Planar

end Geometry

end Tile

end

/- Tile.Geometry.LatticePath -/

section

namespace Tile

namespace Geometry

theorem mem_zip_tail_iff {α : Type*} {l : List α} {s : α × α} :
    s ∈ l.zip l.tail ↔ ∃ i, ∃ h : i + 1 < l.length, s = (l[i], l[i + 1]) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_zip, List.length_tail] at hi
    exact ⟨i, by omega, by simp [List.getElem_zip]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simp; omega, by simp [List.getElem_zip]⟩

/-- **A position path** (plan §7.2/§7.3 "position path"): a nonempty list of lattice
positions, consecutive entries grid-adjacent, no position repeated.  It records geometry
only — no tile types, and no chronological growth order. -/
structure LatticePath (d : ℕ) where
  vertices : List (Position d)
  ne_nil : vertices ≠ []
  chain : vertices.IsChain Adjacent
  nodup : vertices.Nodup

namespace LatticePath

variable {d : ℕ} (P : LatticePath d)

/-- The bonds (consecutive pairs) in path order. -/
def bonds : List (Position d × Position d) := P.vertices.zip P.vertices.tail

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

section Examples

end Examples

end Geometry

end Tile

end

/- Tile.Geometry.Planar.Visibility -/

section

namespace Tile

namespace Geometry

namespace Planar

/-- An obstacle segment or bond: an ordered pair of tile positions (the segment from `4a`
to `4b` on the microgrid). -/
abbrev Segment := Position 2 × Position 2

/-- The microgrid point `x` lies in the closed axis-parallel box spanned by `a` and `b`;
for an axis-parallel segment this is the closed segment. -/
def OnSegment (a b x : Point) : Prop :=
  ((a.1 ≤ x.1 ∧ x.1 ≤ b.1) ∨ (b.1 ≤ x.1 ∧ x.1 ≤ a.1)) ∧
    ((a.2 ≤ x.2 ∧ x.2 ≤ b.2) ∨ (b.2 ≤ x.2 ∧ x.2 ≤ a.2))

/-- The microgrid point `x` lies on the open ray from `m` in direction `e`. -/
def OnOpenRay (m : Point) (e : Direction 2) (x : Point) : Prop :=
  ∃ k : ℤ, 0 < k ∧ x.1 = m.1 + k * (stepVector e).1 ∧ x.2 = m.2 + k * (stepVector e).2

/-- The segment of `s` contains the microgrid point `x`. -/
def SegmentHits (s : Segment) (x : Point) : Prop :=
  OnSegment (scale4Position s.1) (scale4Position s.2) x

/-- **VIS0 visibility** (plan §7.3): the open ray from the midpoint of the bond `(p, q)` in
the viewing direction `e` meets no segment of the obstacle set `O`. -/
def VisibleFrom (O : Set Segment) (e : Direction 2) (p q : Position 2) : Prop :=
  ∀ s ∈ O, ∀ x, OnOpenRay (scale4Midpoint p q) e x → ¬SegmentHits s x

/-- The segment `s` is a horizontal bond in tile column `c` (between `x = c` and
`x = c + 1`) at row `r`. -/
def HorizontalAt (s : Segment) (c r : ℤ) : Prop :=
  s.1 1 = r ∧ s.2 1 = r ∧ ((s.1 0 = c ∧ s.2 0 = c + 1) ∨ (s.1 0 = c + 1 ∧ s.2 0 = c))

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

/-- The bonds of a lattice path as an obstacle set (MW17's path-only visibility). -/
def pathObstacles (P : LatticePath 2) : Set Segment := {s | s ∈ P.bonds}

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

end Planar

end Geometry

end Tile

end

/- Tile.MW17.Successful -/

section

namespace Tile

open Geometry Geometry.Planar

namespace ATAM

namespace Paths

variable {d : ℕ} {PortState : Type*}

namespace TypedPath

variable {law : Model.InteractionLaw PortState}

/-- The position path of a planar typed path: its positions, in order (consecutive
positions are grid-adjacent because consecutive nodes carry a positive step). -/
def toLatticePath (P : TypedPath 2 law) : LatticePath 2 where
  vertices := P.nodes.map Prod.fst
  ne_nil := by simpa using P.ne_nil
  chain := by
    rw [List.isChain_map]
    exact P.chain.imp fun _ _ ⟨e, he, _⟩ => Adjacent.symm ⟨e, he.symm⟩
  nodup := P.nodup

@[simp] theorem toLatticePath_vertices (P : TypedPath 2 law) :
    P.toLatticePath.vertices = P.nodes.map Prod.fst := rfl

end TypedPath

end Paths

end ATAM

namespace MW17

open ATAM ATAM.Paths Simulation

universe u v

variable {Label : Type v} [DecidableEq Label]

namespace HSucc

variable {S : System 2 Label} {h : ℤ} {P : TypedPath 2 S.glue.interactionLaw}

end HSucc

section Instance

variable {SimulatorLabel : Type v} [DecidableEq SimulatorLabel]
  {S : System 2 SimulatorLabel} {N : ℕ} {scale : ℕ+}
  {R : Blocks.Representation 2 2 scale (TileType 2 (GluePort SimulatorLabel))
    (TileType 2 (GluePort (Witness.FlippedL.Label.{u} N)))}

end Instance

section Instance

variable {SimulatorLabel : Type v} [DecidableEq SimulatorLabel]
  {S : System 2 SimulatorLabel} {N : ℕ} {scale : ℕ+}
  {R : Blocks.Representation 2 2 scale (TileType 2 (GluePort SimulatorLabel))
    (TileType 2 (GluePort (Witness.FlippedL.Label.{u} N)))}

end Instance

end MW17

end Tile

end

/- Tile.Geometry.Planar.Polygon -/

section

namespace Tile

namespace Geometry

namespace LatticePath

variable {d : ℕ} (P : LatticePath d)

/-- The `s`-th vertex (total; `0` past the end). -/
def vertexAt (s : ℕ) : Position d := P.vertices.getD s 0

theorem vertexAt_eq {s : ℕ} (hs : s < P.vertices.length) : P.vertexAt s = P.vertices[s] := by
  unfold vertexAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]

theorem adjacent_vertexAt {s : ℕ} (hs : s + 1 < P.vertices.length) :
    Adjacent (P.vertexAt s) (P.vertexAt (s + 1)) := by
  rw [P.vertexAt_eq (by omega), P.vertexAt_eq hs]
  exact P.chain.getElem s hs

theorem vertexAt_inj {s t : ℕ} (hs : s < P.vertices.length) (ht : t < P.vertices.length)
    (h : P.vertexAt s = P.vertexAt t) : s = t := by
  rw [P.vertexAt_eq hs, P.vertexAt_eq ht] at h
  exact (P.nodup.getElem_inj_iff).mp h

theorem bond_vertexAt {s : ℕ} (hs : s + 1 < P.vertices.length) :
    (P.vertexAt s, P.vertexAt (s + 1)) ∈ P.bonds :=
  P.mem_bonds_iff.mpr ⟨s, hs, by rw [P.vertexAt_eq (by omega), P.vertexAt_eq hs]⟩

end LatticePath

namespace Planar

/-- The `k`-th microgrid point of the bond `A → B` (`k = 0`: `4A`, `k = 4`: `4B`). -/
def segPt (A B : Position 2) (k : ℕ) : Point :=
  (4 * A 0 + (k : ℤ) * (B 0 - A 0), 4 * A 1 + (k : ℤ) * (B 1 - A 1))

theorem adjacent_coords {A B : Position 2} (h : Adjacent A B) :
    (B 0 = A 0 + 1 ∧ B 1 = A 1) ∨ (B 0 = A 0 - 1 ∧ B 1 = A 1) ∨
      (B 0 = A 0 ∧ B 1 = A 1 + 1) ∨ (B 0 = A 0 ∧ B 1 = A 1 - 1) := by
  have := unitStep_ofPosition_iff.mpr h
  simpa [UnitStep] using this

theorem segPt_cases {A B : Position 2} (h : Adjacent A B) :
    (B 0 = A 0 + 1 ∧ B 1 = A 1 ∧ ∀ k : ℕ, segPt A B k = (4 * A 0 + k, 4 * A 1)) ∨
      (B 0 = A 0 - 1 ∧ B 1 = A 1 ∧ ∀ k : ℕ, segPt A B k = (4 * A 0 - k, 4 * A 1)) ∨
      (B 0 = A 0 ∧ B 1 = A 1 + 1 ∧ ∀ k : ℕ, segPt A B k = (4 * A 0, 4 * A 1 + k)) ∨
      (B 0 = A 0 ∧ B 1 = A 1 - 1 ∧ ∀ k : ℕ, segPt A B k = (4 * A 0, 4 * A 1 - k)) := by
  rcases adjacent_coords h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl ⟨h0, h1, fun k => by simp [segPt, h0, h1]⟩
  · exact Or.inr (Or.inl ⟨h0, h1, fun k => by simp [segPt, h0, h1]; ring⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h0, h1, fun k => by simp [segPt, h0, h1]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h0, h1, fun k => by simp [segPt, h0, h1]; ring⟩))

theorem segPt_zero (A B : Position 2) : segPt A B 0 = scale4Position A := by
  simp [segPt, scale4Position]

theorem segPt_four (A B : Position 2) : segPt A B 4 = scale4Position B := by
  simp only [segPt, scale4Position, Nat.cast_ofNat, Prod.mk.injEq]
  constructor <;> ring

theorem segPt_unitStep {A B : Position 2} (h : Adjacent A B) (k : ℕ) :
    UnitStep (segPt A B k) (segPt A B (k + 1)) := by
  rcases segPt_cases h with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;>
    rw [e, e] <;> dsimp only [UnitStep] <;> push_cast <;> omega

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

/-- The `n`-th microgrid point along the sequence `p`, started at index `b`: point
`n mod 4` of the bond `p (b + n/4) → p (b + n/4 + 1)`. -/
def walkPt (p : ℕ → Position 2) (b n : ℕ) : Point :=
  segPt (p (b + n / 4)) (p (b + n / 4 + 1)) (n % 4)

theorem walkPt_unitStep {p : ℕ → Position 2} {b n : ℕ}
    (h : Adjacent (p (b + n / 4)) (p (b + n / 4 + 1))) :
    UnitStep (walkPt p b n) (walkPt p b (n + 1)) := by
  unfold walkPt
  by_cases hn : n % 4 < 3
  · rw [show (n + 1) / 4 = n / 4 by omega, show (n + 1) % 4 = n % 4 + 1 by omega]
    exact segPt_unitStep h _
  · rw [show (n + 1) / 4 = n / 4 + 1 by omega, show (n + 1) % 4 = 0 by omega,
      show n % 4 = 3 by omega, segPt_zero, show b + (n / 4 + 1) = b + n / 4 + 1 by omega,
      ← segPt_four (p (b + n / 4)) (p (b + n / 4 + 1))]
    exact segPt_unitStep h 3

theorem walkPt_of_mod {p : ℕ → Position 2} {b n : ℕ} (hn : n % 4 = 0) :
    walkPt p b n = scale4Position (p (b + n / 4)) := by
  rw [walkPt, hn, segPt_zero]

/-- **GEO5 data** (D r08 C4 binders, positional form).  A finite simple position path `P`,
indices `i < j < |P| − 1` whose bonds `g_i = P_i P_(i+1)` and `g_j` point east, `g_j`
south-visible in the whole of `P`, `Δ = P_j − P_i` with `Δ_x > 0`; a position sequence `q`
satisfying the positional pump equations (`q_v = P_v` for `v ≤ j`, `q_(v+d) = q_v + Δ` for
`v ≥ i`, `d = j − i`), simple on `q[0..K]` with `K ≥ j + 1`; an index `a ≤ j` attaining the
global prefix minimum `x_min = min {x(P_s) | s ≤ j}`; and a baseline `Y` at least two below
every vertex of `q[0..K]` (which contains `P[0..j]`).  No tile type, seed or production
enters; the typed adapter (`TypedPath.pumpWord` positions) is downstream. -/
structure PumpPolygonData where
  /-- The original path. -/
  P : LatticePath 2
  /-- First pump index. -/
  i : ℕ
  /-- Second pump index. -/
  j : ℕ
  hij : i < j
  hj : j + 1 < P.vertices.length
  east_i : (P.vertexAt (i + 1)) 0 = (P.vertexAt i) 0 + 1 ∧
    (P.vertexAt (i + 1)) 1 = (P.vertexAt i) 1
  east_j : (P.vertexAt (j + 1)) 0 = (P.vertexAt j) 0 + 1 ∧
    (P.vertexAt (j + 1)) 1 = (P.vertexAt j) 1
  vis_j : VisibleFrom (pathObstacles P) south (P.vertexAt j) (P.vertexAt (j + 1))
  dx_pos : (P.vertexAt i) 0 < (P.vertexAt j) 0
  /-- The positional pump sequence. -/
  q : ℕ → Position 2
  q_prefix : ∀ v ≤ j, q v = P.vertexAt v
  q_period : ∀ v, i ≤ v → q (v + (j - i)) = Position.translate (P.vertexAt j - P.vertexAt i) (q v)
  /-- Last index of the simple pump prefix. -/
  K : ℕ
  hK : j + 1 ≤ K
  q_simple : ∀ u ≤ K, ∀ v ≤ K, q u = q v → u = v
  /-- An index attaining the global prefix minimum of `x` over `P[0..j]`. -/
  a : ℕ
  a_le : a ≤ j
  a_min : ∀ s ≤ j, (P.vertexAt a) 0 ≤ (P.vertexAt s) 0
  /-- The low baseline. -/
  Y : ℤ
  Y_low : ∀ v ≤ K, Y + 2 ≤ (q v) 1

namespace PumpPolygonData

variable (D : PumpPolygonData)

/-- `x_min = x(P_a)`. -/
def xm : ℤ := (D.P.vertexAt D.a) 0

/-- `y(P_a)`. -/
def ya : ℤ := (D.P.vertexAt D.a) 1

/-- `x(P_j)`. -/
def xj : ℤ := (D.P.vertexAt D.j) 0

/-- `y(P_j)`. -/
def yj : ℤ := (D.P.vertexAt D.j) 1

theorem xm_le {s : ℕ} (hs : s ≤ D.j) : D.xm ≤ (D.P.vertexAt s) 0 := D.a_min s hs

theorem a_lt : D.a < D.j := by
  rcases Nat.lt_or_ge D.a D.j with h | h
  · exact h
  · have h1 := D.a_min D.i D.hij.le
    have h2 : D.a = D.j := le_antisymm D.a_le h
    have := D.dx_pos
    rw [h2] at h1
    omega

theorem ylow_P {s : ℕ} (hs : s ≤ D.j) : D.Y + 2 ≤ (D.P.vertexAt s) 1 := by
  have h := D.Y_low s (by have := D.hK; omega)
  rwa [D.q_prefix s hs] at h

theorem adjP {s : ℕ} (hs : s ≤ D.j) : Adjacent (D.P.vertexAt s) (D.P.vertexAt (s + 1)) :=
  D.P.adjacent_vertexAt (by have := D.hj; omega)

theorem injP {s t : ℕ} (hs : s ≤ D.j + 1) (ht : t ≤ D.j + 1)
    (h : D.P.vertexAt s = D.P.vertexAt t) : s = t :=
  D.P.vertexAt_inj (by have := D.hj; omega) (by have := D.hj; omega) h

/-- Length of the right wall `m_j → B`. -/
def L4 : ℕ := (4 * (D.yj - D.Y)).toNat

/-- Length of the bottom `B → (x_min − 2, Y)`. -/
def L5 : ℕ := (4 * (D.xj - D.xm) + 10).toNat

/-- Length of the left wall `(x_min − 2, Y) → A`. -/
def L6 : ℕ := (4 * (D.ya - D.Y)).toNat

/-- Start of the original arc `P[a..j]` in the cycle. -/
def S1 (_D : PumpPolygonData) : ℕ := 8

/-- Start of the half-edge `P_j → m_j`. -/
def S2 : ℕ := 8 + 4 * (D.j - D.a)

/-- Start of the right wall. -/
def S3 : ℕ := D.S2 + 2

/-- Start of the bottom. -/
def S4 : ℕ := D.S3 + D.L4

/-- Start of the left wall. -/
def S5 : ℕ := D.S4 + D.L5

/-- Length of the cycle. -/
def S6 : ℕ := D.S5 + D.L6

theorem facts :
    (D.L4 : ℤ) = 4 * (D.yj - D.Y) ∧ (D.L5 : ℤ) = 4 * (D.xj - D.xm) + 10 ∧
      (D.L6 : ℤ) = 4 * (D.ya - D.Y) ∧ D.S1 = 8 ∧ D.S2 = 8 + 4 * (D.j - D.a) ∧
      D.S3 = D.S2 + 2 ∧ D.S4 = D.S3 + D.L4 ∧ D.S5 = D.S4 + D.L5 ∧ D.S6 = D.S5 + D.L6 ∧
      D.a < D.j ∧ D.xm ≤ D.xj ∧ D.Y + 2 ≤ D.ya ∧ D.Y + 2 ≤ D.yj := by
  have hyj := D.ylow_P le_rfl
  have hya := D.ylow_P D.a_le
  have hx := D.xm_le (le_refl D.j)
  refine ⟨Int.toNat_of_nonneg (by unfold yj at *; omega),
    Int.toNat_of_nonneg (by unfold xj at *; omega),
    Int.toNat_of_nonneg (by unfold ya at *; omega), rfl, rfl, rfl, rfl, rfl, rfl, D.a_lt, hx,
    hya, hyj⟩

/-- Piece 1: `A → P_a`. -/
def f1 (n : ℕ) : Point := (4 * D.xm - 8 + n, 4 * D.ya)

/-- Piece 2: the original arc `P[a..j]`. -/
def f2 (n : ℕ) : Point := walkPt D.P.vertexAt D.a n

/-- Piece 3: the half-edge `P_j → m_j`. -/
def f3 (n : ℕ) : Point := (4 * D.xj + n, 4 * D.yj)

/-- Piece 4: the right wall `m_j → B`. -/
def f4 (n : ℕ) : Point := (4 * D.xj + 2, 4 * D.yj - n)

/-- Piece 5: the bottom `B → (x_min − 2, Y)`. -/
def f5 (n : ℕ) : Point := (4 * D.xj + 2 - n, 4 * D.Y)

/-- Piece 6: the left wall `(x_min − 2, Y) → A`. -/
def f6 (n : ℕ) : Point := (4 * D.xm - 8, 4 * D.Y + n)

/-- The cycle's vertex sequence. -/
def vertex (N : ℕ) : Point :=
  if N < D.S1 then D.f1 N
  else if N < D.S2 then D.f2 (N - D.S1)
  else if N < D.S3 then D.f3 (N - D.S2)
  else if N < D.S4 then D.f4 (N - D.S3)
  else if N < D.S5 then D.f5 (N - D.S4)
  else D.f6 (N - D.S5)

theorem f2_eq (n : ℕ) :
    D.f2 n = segPt (D.P.vertexAt (D.a + n / 4)) (D.P.vertexAt (D.a + n / 4 + 1)) (n % 4) := rfl

theorem f2_zero : D.f2 0 = (4 * D.xm, 4 * D.ya) := by
  rw [f2, walkPt_of_mod (by norm_num)]; rfl

theorem f2_end : D.f2 (4 * (D.j - D.a)) = (4 * D.xj, 4 * D.yj) := by
  rw [f2, walkPt_of_mod (by omega), show D.a + 4 * (D.j - D.a) / 4 = D.j by
    have := D.a_lt; omega]
  rfl

theorem f3_eq (n : ℕ) : D.f3 n = segPt (D.P.vertexAt D.j) (D.P.vertexAt (D.j + 1)) n := by
  simp [f3, segPt, D.east_j.1, D.east_j.2, xj, yj]

theorem vertex_f1 {N : ℕ} (hN : N ≤ D.S1) : D.vertex N = D.f1 N := by
  obtain ⟨-, -, -, h1, h2, -⟩ := D.facts
  have := D.a_lt
  rcases Nat.lt_or_ge N D.S1 with hlt | hge
  · rw [vertex, if_pos hlt]
  · obtain rfl : N = D.S1 := by omega
    rw [vertex, if_neg (lt_irrefl _), if_pos (show D.S1 < D.S2 by omega), Nat.sub_self, f2_zero]
    simp [f1, h1]

theorem vertex_f2 {N : ℕ} (h0 : D.S1 ≤ N) (hN : N ≤ D.S2) : D.vertex N = D.f2 (N - D.S1) := by
  obtain ⟨-, -, -, h1, h2, h3, -⟩ := D.facts
  rcases Nat.lt_or_ge N D.S2 with hlt | hge
  · rw [vertex, if_neg (show ¬N < D.S1 by omega), if_pos hlt]
  · obtain rfl : N = D.S2 := by omega
    rw [vertex, if_neg (show ¬D.S2 < D.S1 by omega), if_neg (lt_irrefl _),
      if_pos (show D.S2 < D.S3 by omega), Nat.sub_self,
      show D.S2 - D.S1 = 4 * (D.j - D.a) by omega, f2_end]
    simp [f3]

theorem vertex_f3 {N : ℕ} (h0 : D.S2 ≤ N) (hN : N ≤ D.S3) : D.vertex N = D.f3 (N - D.S2) := by
  obtain ⟨hL4, -, -, h1, h2, h3, h4, -⟩ := D.facts
  have hy := D.facts.2.2.2.2.2.2.2.2.2.2.2.2
  rcases Nat.lt_or_ge N D.S3 with hlt | hge
  · rw [vertex, if_neg (show ¬N < D.S1 by omega), if_neg (show ¬N < D.S2 by omega), if_pos hlt]
  · obtain rfl : N = D.S3 := by omega
    rw [vertex, if_neg (show ¬D.S3 < D.S1 by omega), if_neg (show ¬D.S3 < D.S2 by omega),
      if_neg (lt_irrefl _), if_pos (show D.S3 < D.S4 by omega), Nat.sub_self,
      show D.S3 - D.S2 = 2 by omega]
    simp [f3, f4]

theorem vertex_f4 {N : ℕ} (h0 : D.S3 ≤ N) (hN : N ≤ D.S4) : D.vertex N = D.f4 (N - D.S3) := by
  obtain ⟨hL4, hL5, -, h1, h2, h3, h4, h5, -⟩ := D.facts
  have hx := D.facts.2.2.2.2.2.2.2.2.2.2.1
  rcases Nat.lt_or_ge N D.S4 with hlt | hge
  · rw [vertex, if_neg (show ¬N < D.S1 by omega), if_neg (show ¬N < D.S2 by omega),
      if_neg (show ¬N < D.S3 by omega), if_pos hlt]
  · obtain rfl : N = D.S4 := by omega
    rw [vertex, if_neg (show ¬D.S4 < D.S1 by omega), if_neg (show ¬D.S4 < D.S2 by omega),
      if_neg (show ¬D.S4 < D.S3 by omega), if_neg (lt_irrefl _),
      if_pos (show D.S4 < D.S5 by omega), Nat.sub_self, show D.S4 - D.S3 = D.L4 by omega]
    simp only [f4, f5, Prod.mk.injEq, Nat.cast_zero]
    omega

theorem vertex_f5 {N : ℕ} (h0 : D.S4 ≤ N) (hN : N ≤ D.S5) : D.vertex N = D.f5 (N - D.S4) := by
  obtain ⟨hL4, hL5, hL6, h1, h2, h3, h4, h5, -⟩ := D.facts
  rcases Nat.lt_or_ge N D.S5 with hlt | hge
  · rw [vertex, if_neg (show ¬N < D.S1 by omega), if_neg (show ¬N < D.S2 by omega),
      if_neg (show ¬N < D.S3 by omega), if_neg (show ¬N < D.S4 by omega), if_pos hlt]
  · obtain rfl : N = D.S5 := by omega
    rw [vertex, if_neg (show ¬D.S5 < D.S1 by omega), if_neg (show ¬D.S5 < D.S2 by omega),
      if_neg (show ¬D.S5 < D.S3 by omega), if_neg (show ¬D.S5 < D.S4 by omega),
      if_neg (lt_irrefl _), Nat.sub_self, show D.S5 - D.S4 = D.L5 by omega]
    simp only [f5, f6, Prod.mk.injEq, Nat.cast_zero]
    omega

theorem vertex_f6 {N : ℕ} (h0 : D.S5 ≤ N) : D.vertex N = D.f6 (N - D.S5) := by
  obtain ⟨-, -, -, h1, h2, h3, h4, h5, -⟩ := D.facts
  rw [vertex, if_neg (show ¬N < D.S1 by omega), if_neg (show ¬N < D.S2 by omega),
    if_neg (show ¬N < D.S3 by omega), if_neg (show ¬N < D.S4 by omega),
    if_neg (show ¬N < D.S5 by omega)]

theorem f1_step {n : ℕ} : UnitStep (D.f1 n) (D.f1 (n + 1)) := by
  dsimp only [f1, UnitStep]; push_cast; omega

theorem f3_step {n : ℕ} : UnitStep (D.f3 n) (D.f3 (n + 1)) := by
  dsimp only [f3, UnitStep]; push_cast; omega

theorem f4_step {n : ℕ} : UnitStep (D.f4 n) (D.f4 (n + 1)) := by
  dsimp only [f4, UnitStep]; push_cast; omega

theorem f5_step {n : ℕ} : UnitStep (D.f5 n) (D.f5 (n + 1)) := by
  dsimp only [f5, UnitStep]; push_cast; omega

theorem f6_step {n : ℕ} : UnitStep (D.f6 n) (D.f6 (n + 1)) := by
  dsimp only [f6, UnitStep]; push_cast; omega

theorem f2_step {n : ℕ} (hn : n < 4 * (D.j - D.a)) : UnitStep (D.f2 n) (D.f2 (n + 1)) :=
  walkPt_unitStep (D.adjP (by omega))

theorem step {N : ℕ} (hN : N < D.S6) : UnitStep (D.vertex N) (D.vertex (N + 1)) := by
  obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6, -⟩ := D.facts
  by_cases c1 : N < D.S1
  · rw [D.vertex_f1 (by omega), D.vertex_f1 (by omega)]; exact D.f1_step
  by_cases c2 : N < D.S2
  · rw [D.vertex_f2 (by omega) (by omega), D.vertex_f2 (by omega) (by omega),
      show N + 1 - D.S1 = N - D.S1 + 1 by omega]
    exact D.f2_step (by omega)
  by_cases c3 : N < D.S3
  · rw [D.vertex_f3 (by omega) (by omega), D.vertex_f3 (by omega) (by omega),
      show N + 1 - D.S2 = N - D.S2 + 1 by omega]
    exact D.f3_step
  by_cases c4 : N < D.S4
  · rw [D.vertex_f4 (by omega) (by omega), D.vertex_f4 (by omega) (by omega),
      show N + 1 - D.S3 = N - D.S3 + 1 by omega]
    exact D.f4_step
  by_cases c5 : N < D.S5
  · rw [D.vertex_f5 (by omega) (by omega), D.vertex_f5 (by omega) (by omega),
      show N + 1 - D.S4 = N - D.S4 + 1 by omega]
    exact D.f5_step
  · rw [D.vertex_f6 (by omega), D.vertex_f6 (by omega), show N + 1 - D.S5 = N - D.S5 + 1 by omega]
    exact D.f6_step

theorem closed : D.vertex D.S6 = D.vertex 0 := by
  obtain ⟨-, -, hL6, h1, -, -, -, -, h6, -⟩ := D.facts
  rw [D.vertex_f6 (by omega), D.vertex_f1 (by omega), h6, show D.S5 + D.L6 - D.S5 = D.L6 by omega]
  simp only [f6, f1, Prod.mk.injEq, Nat.cast_zero]
  omega

/-- **The canonical pump polygon** Γ (GEO5): the six-piece closed microgrid walk. -/
def polygon : ClosedWalk where
  length := D.S6
  vertex := D.vertex
  step _ h := D.step h
  closed := D.closed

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
  simp only [Position.translate, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply]
  omega

theorem tail_ne {u w : ℕ} (hu : u ≤ D.j) (hw1 : D.j + 1 ≤ w) (hw2 : w ≤ D.K) :
    D.q w ≠ D.P.vertexAt u := fun h => by
  have := D.q_simple w hw2 u (by have := D.hK; omega) (h.trans (D.q_prefix u hu).symm)
  omega

/-- The microgrid walk of the canonical suffix `q[j+1..]`. -/
def tailPt (N : ℕ) : Point := walkPt D.q (D.j + 1) N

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

namespace PolygonExample

end PolygonExample

end Planar

end Geometry

end Tile

end

/- Tile.MW17.PumpVisibility -/

section

namespace Tile

namespace MW17

open Geometry Geometry.Planar

/-- The bonds of the pump prefix `q[0..K]`, as an obstacle set. -/
def pumpObstacles (q : ℕ → Position 2) (K : ℕ) : Set Segment :=
  {s | ∃ v, v + 1 ≤ K ∧ s = (q v, q (v + 1))}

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

namespace PumpVisibilityExample

end PumpVisibilityExample

end MW17

end Tile

end

/- Tile.MW17.Visibility -/

section

namespace Tile

open Geometry Geometry.Planar

namespace ATAM

namespace Paths

namespace TypedPath

variable {PortState : Type*} {law : Model.InteractionLaw PortState}

end TypedPath

end Paths

end ATAM

namespace MW17

open ATAM ATAM.Paths

/-- The bond `P_s P_(s+1)` is horizontal with orientation `ε` (east for `positive`). -/
def SignedAt (P : LatticePath 2) (ε : AxisSign) (s : ℕ) : Prop :=
  (P.vertexAt (s + 1)) 0 = (P.vertexAt s) 0 + ε.coefficient ∧
    (P.vertexAt (s + 1)) 1 = (P.vertexAt s) 1

/-- The bond `P_s P_(s+1)` is south-visible in the whole of `P`. -/
def VisibleAt (P : LatticePath 2) (s : ℕ) : Prop :=
  VisibleFrom (pathObstacles P) south (P.vertexAt s) (P.vertexAt (s + 1))

/-- The tile column of a horizontal bond of orientation `ε` starting at `P_s`. -/
def bondColumn (P : LatticePath 2) (ε : AxisSign) (s : ℕ) : ℤ :=
  match ε with
  | .positive => (P.vertexAt s) 0
  | .negative => (P.vertexAt s) 0 - 1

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

section Typed

variable {PortState : Type*} {law : Model.InteractionLaw PortState}

end Typed

variable {PortState : Type*} {law : Model.InteractionLaw PortState}

/-- **Supplied REP data** (P r07 / D r08 convention): for the planar typed path `P`, the sign
`ε`, the column `c` of `ℓ` (`ℓ_x = c + 1/2`) and the scale `m`, the indices `p < i < j`, the
signs, the whole-`P` south visibility of `g_p`, `g_i`, `g_j`, `g_p` in column `c`, equal output
glue at `i`, `j` on face `ε`, `ε(x(P_i) − ℓ_x) > 0`, `εΔ_x ≥ 3m` and `|Δ_y| ≤ 3m`.  A data-only
record: no field asserts visibility in a pumped path, a branch or a contradiction. -/
structure RepData (P : TypedPath 2 law) (ε : AxisSign) (c m : ℤ) where
  /-- The lowest `ℓ`-crossing index. -/
  p : ℕ
  /-- First repetition index. -/
  i : ℕ
  /-- Second repetition index. -/
  j : ℕ
  p_lt_i : p < i
  i_lt_j : i < j
  j_succ_lt : j + 1 < P.nodes.length
  sign_p : SignedAt P.toLatticePath ε p
  sign_i : SignedAt P.toLatticePath ε i
  sign_j : SignedAt P.toLatticePath ε j
  col_p : bondColumn P.toLatticePath ε p = c
  vis_p : VisibleAt P.toLatticePath p
  vis_i : VisibleAt P.toLatticePath i
  vis_j : VisibleAt P.toLatticePath j
  label : (P.nodes[j]'(by omega)).2 ⟨0, ε⟩ = (P.nodes[i]'(by omega)).2 ⟨0, ε⟩
  side : 0 < ε.coefficient * (2 * (P.toLatticePath.vertexAt i) 0 - (2 * c + 1))
  disp : 3 * m ≤ ε.coefficient *
    ((P.toLatticePath.vertexAt j) 0 - (P.toLatticePath.vertexAt i) 0)
  dy : |(P.toLatticePath.vertexAt j) 1 - (P.toLatticePath.vertexAt i) 1| ≤ 3 * m

namespace RepData

variable {P : TypedPath 2 law} {ε : AxisSign} {c m : ℤ} (R : RepData P ε c m)

end RepData

/-- The VIS2 contradiction data (east case, P r02 E1): a simple path `P`, east bonds `g_j`
before `g_i` (`j + 2 ≤ i`), both south-visible in `P`, with `x_i < x_j`, and a baseline `Y`
at least two below every vertex of `P`. -/
structure OrderPolygonData where
  /-- The path. -/
  P : LatticePath 2
  /-- The later bond index. -/
  i : ℕ
  /-- The earlier bond index. -/
  j : ℕ
  hji : j + 2 ≤ i
  hi : i + 1 < P.vertices.length
  east_i : SignedAt P .positive i
  east_j : SignedAt P .positive j
  vis_i : VisibleAt P i
  vis_j : VisibleAt P j
  hx : (P.vertexAt i) 0 < (P.vertexAt j) 0
  /-- The baseline. -/
  Y : ℤ
  Y_low : ∀ s < P.vertices.length, Y + 2 ≤ (P.vertexAt s) 1

namespace OrderPolygonData

variable (D : OrderPolygonData)

end OrderPolygonData

namespace VisibilityExample

open ATAM.Paths.Example (unitLaw unitTile)

end VisibilityExample

end MW17

end Tile

end

/- Lemmas.F11Pump -/

section

namespace MW17.Pump

open Tile Tile.ATAM MW17

variable {Label : Type*} [DecidableEq Label]

/-- Translate a tile by `v`, keeping its type. -/
def trT (v : MW17.Pos) (a : PTile Label) : PTile Label := (a.1 + v, a.2)

/-- `n • v`, written out on coordinates. -/
def scaleV (n : ℕ) (v : MW17.Pos) : MW17.Pos := fun k => (n : ℤ) * v k

/-- The pumping vector `Δ = pos P_j - pos P_i`. -/
def delta (P : List (PTile Label)) (i j : ℕ) : MW17.Pos := ps P j - ps P i

/-- The pumping of `P` between `i` and `j`, as a function of the index. -/
def pumpW (P : List (PTile Label)) (i j t : ℕ) : PTile Label :=
  if t ≤ i then tl P t
  else trT (scaleV ((t - i - 1) / (j - i)) (delta P i j)) (tl P (i + 1 + (t - i - 1) % (j - i)))

/-- The prefix `q[0..n-1]` of the pumping, as a list of `n` tiles. -/
def pumpL (P : List (PTile Label)) (i j n : ℕ) : List (PTile Label) :=
  (List.range n).map (pumpW P i j)

omit [DecidableEq Label] in
theorem trT_zero (a : PTile Label) : trT (0 : MW17.Pos) a = a := by
  simp [trT]

omit [DecidableEq Label] in
theorem trT_trT (u v : MW17.Pos) (a : PTile Label) : trT v (trT u a) = trT (u + v) a := by
  simp [trT, add_assoc]

theorem scaleV_zero (v : MW17.Pos) : scaleV 0 v = 0 := by
  funext k; simp [scaleV]

theorem scaleV_succ (n : ℕ) (v : MW17.Pos) : scaleV (n + 1) v = scaleV n v + v := by
  funext k; simp [scaleV, add_mul]

omit [DecidableEq Label] in
/-- `q_t = P_t` for `t ≤ j`. -/
theorem pumpW_of_le (P : List (PTile Label)) {i j t : ℕ} (hij : i < j) (ht : t ≤ j) :
    pumpW P i j t = tl P t := by
  unfold pumpW
  split_ifs with h
  · rfl
  · have h1 : t - i - 1 < j - i := by omega
    rw [Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1, scaleV_zero, trT_zero]
    congr 1
    omega

omit [DecidableEq Label] in
/-- `q_{t+d} = q_t + Δ` for `t > i`, tiles included. -/
theorem pumpW_period (P : List (PTile Label)) {i j t : ℕ} (hij : i < j) (ht : i < t) :
    pumpW P i j (t + (j - i)) = trT (delta P i j) (pumpW P i j t) := by
  have hd : 0 < j - i := by omega
  have e : t + (j - i) - i - 1 = (t - i - 1) + (j - i) := by omega
  unfold pumpW
  rw [if_neg (by omega), if_neg (by omega), e, Nat.add_div_right _ hd, Nat.add_mod_right, trT_trT,
    ← scaleV_succ]

omit [DecidableEq Label] in
/-- At `t = i` the period holds for positions only: `pos q_j = pos q_i + Δ`. -/
theorem pumpW_period_i (P : List (PTile Label)) {i j : ℕ} (hij : i < j) :
    (pumpW P i j (i + (j - i))).1 = (pumpW P i j i).1 + delta P i j := by
  rw [show i + (j - i) = j by omega, pumpW_of_le P hij le_rfl, pumpW_of_le P hij hij.le]
  funext k
  simp [delta, ps]

omit [DecidableEq Label] in
theorem pumpL_length (P : List (PTile Label)) (i j n : ℕ) : (pumpL P i j n).length = n := by
  simp [pumpL]

omit [DecidableEq Label] in
theorem tl_pumpL (P : List (PTile Label)) {i j n t : ℕ} (ht : t < n) :
    tl (pumpL P i j n) t = pumpW P i j t := by
  simp [tl, pumpL, ht]

omit [DecidableEq Label] in
theorem ps_pumpL (P : List (PTile Label)) {i j n t : ℕ} (ht : t < n) :
    ps (pumpL P i j n) t = (pumpW P i j t).1 := by
  simp [ps, tl_pumpL P ht]

end MW17.Pump

end

/- Lemmas.PlanarToolkit -/

section

namespace MW17.Planar

open Tile.Geometry.Planar Tile.Geometry.Planar.ClosedWalk

/-- The doubled-lattice point of the midpoint of the lattice edge `p q`. -/
def midP (p q : MW17.Pos) : Point := (p 0 + q 0, p 1 + q 1)

end MW17.Planar

end

/- lemmas.TNPrefix -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u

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

end FlippedL

end MW17

end

/- Lemmas.CurveKit -/

section

namespace MW17.Curve

open Tile Tile.ATAM Tile.Geometry Tile.Geometry.Planar Tile.Geometry.Planar.ClosedWalk

open MW17 MW17.Planar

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

/-- A finite point sequence `f 0, …, f (n - 1)`. -/
structure Seg where
  n : ℕ
  f : ℕ → Point

namespace Seg

def Steps (A : Seg) : Prop := ∀ i, i + 1 < A.n → UnitStep (A.f i) (A.f (i + 1))

variable {A : Seg} {hs : A.Steps} {hc : 0 < A.n → UnitStep (A.f (A.n - 1)) (A.f 0)}

section cat4

variable {A B C D : Seg}

end cat4

end Seg

/-- Vertical run `(x, y0 + σ i)`, `i < n`. -/
def vert (x y0 σ : ℤ) (n : ℕ) : Seg := ⟨n, fun i => (x, y0 + σ * i)⟩

/-- Horizontal run `(x0 + σ i, y)`, `i < n`. -/
def horiz (x0 y σ : ℤ) (n : ℕ) : Seg := ⟨n, fun i => (x0 + σ * i, y)⟩

@[simp] theorem vert_n (x y0 σ : ℤ) (n : ℕ) : (vert x y0 σ n).n = n := rfl

@[simp] theorem horiz_n (x0 y σ : ℤ) (n : ℕ) : (horiz x0 y σ n).n = n := rfl

end MW17.Curve

end

/- Lemmas.GrowsProduced -/

section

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

/- Lemmas.SeedBelow -/

section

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

/- Lemmas.F9PUFinite -/

section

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

/-- Finiteness of successful paths uses the shape facts, independently of the width threshold. -/
theorem pu_finite_instance_without_threshold (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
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

/- Lemmas.F12Stop -/

section

namespace MW17.PumpStop

open Tile Tile.ATAM MW17 MW17.Pump

open Tile.Geometry

variable {Label : Type*} [DecidableEq Label]

/-- Interactions are invariant under simultaneous translation. -/
theorem interacts_translate {S : System 2 Label} {a b : PTile Label}
    (v : MW17.Pos) (h : Interacts S a b) :
    Interacts S (trT v a) (trT v b) := by
  obtain ⟨e, he, hb⟩ := h
  refine ⟨e, ?_, ?_⟩
  · funext k
    have hk := congrFun he k
    simp only [Position.translate_apply] at hk ⊢
    simp only [trT, Pi.add_apply] at *
    omega
  · exact hb

/-- Every type occurring in the pumped word belongs to the inventory. -/
theorem pump_inventory {S : System 2 Label} {P : List (PTile Label)}
    {i j : ℕ} (hij : i < j) (hj : j + 1 < P.length)
    (hinv : ∀ a ∈ P, a.2 ∈ S.tileSet) (t : ℕ) :
    (pumpW P i j t).2 ∈ S.tileSet := by
  by_cases ht : t ≤ j
  · rw [pumpW_of_le P hij ht]
    have htP : t < P.length := by omega
    apply hinv
    have hm : P[t] ∈ P := List.getElem_mem htP
    simpa [tl, htP] using hm
  · have hd : 0 < j - i := by omega
    have hr : (t - i - 1) % (j - i) < j - i :=
      Nat.mod_lt _ hd
    have hb : i + 1 + (t - i - 1) % (j - i) < P.length := by
      omega
    have hm :
        tl P (i + 1 + (t - i - 1) % (j - i)) ∈ P := by
      have hx : P[i + 1 + (t - i - 1) % (j - i)] ∈ P :=
        List.getElem_mem hb
      simpa [tl, hb] using hx
    have htInv := hinv _ hm
    unfold pumpW
    rw [if_neg (by omega)]
    simpa [trT] using htInv

/-- The first tile past the seam has the position of P_{j+1}. -/
theorem pump_succ_pos {P : List (PTile Label)} {s : Side} {i j : ℕ}
    (hij : i < j) (hi : OutputDir P i s.dir)
    (hj' : OutputDir P j s.dir) :
    (pumpW P i j (j + 1)).1 = ps P (j + 1) := by
  have he : (pumpW P i j (j + 1)).1 = ps P (i + 1) + delta P i j := by
    rw [show j + 1 = (i + 1) + (j - i) by omega, pumpW_period P hij (by omega),
      pumpW_of_le P hij (by omega)]
    rfl
  rw [he]
  have hi' := hi.2
  have hj'' := hj'.2
  funext k
  have hik := congrFun hi' k
  have hjk := congrFun hj'' k
  simp only [Position.translate_apply] at hik hjk
  simp only [delta, Pi.add_apply, Pi.sub_apply]
  omega

end MW17.PumpStop

end

/- Lemmas.F12StopB -/

section

namespace MW17.PumpStop

open Tile Tile.ATAM MW17 MW17.Pump

open Tile.Geometry

variable {Label : Type*} [DecidableEq Label]

/-- In dimension two, the step vector determines the direction. -/
private theorem direction_eq_of_step_eq {e f : Direction 2}
    (h : e.step = f.step) : e = f := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  rcases dir_cases e with rfl | rfl | rfl | rfl <;>
    rcases dir_cases f with rfl | rfl | rfl | rfl <;>
    simp only [east_step_zero, east_step_one, west_step_zero, west_step_one,
      north_step_zero, north_step_one, south_step_zero, south_step_one] at h0 h1 ⊢ <;>
    omega

/-- A path tile has at most one output direction. -/
private theorem outputDir_unique {P : List (PTile Label)} {r : ℕ}
    {e f : Direction 2} (he : OutputDir P r e) (hf : OutputDir P r f) : e = f := by
  apply direction_eq_of_step_eq
  apply pos_ext
  · have he0 := congrFun he.2 0
    have hf0 := congrFun hf.2 0
    simp only [Position.translate_apply] at he0 hf0
    omega
  · have he1 := congrFun he.2 1
    have hf1 := congrFun hf.2 1
    simp only [Position.translate_apply] at he1 hf1
    omega

/-- The pumping is a chain. The seam at `j` uses the equal glue types. -/
theorem pump_chain {S : System 2 Label} {P : List (PTile Label)} {s : Side} {i j : ℕ}
    (hP : IsPath S P) (hij : i < j) (hj : j + 1 < P.length)
    (hi : OutputDir P i s.dir) (hj' : OutputDir P j s.dir)
    (hg : SameGlueType P i j) :
    ∀ t, Interacts S (pumpW P i j t) (pumpW P i j (t + 1)) := by
  have hsame : ty P i s.dir = ty P j s.dir := by
    rcases hg with ⟨e, f, hei, hej, hglue⟩
    have he : e = s.dir := outputDir_unique hei hi
    have hf : f = s.dir := outputDir_unique hej hj'
    rw [he, hf] at hglue
    exact hglue

  have hseam :
      Interacts S (tl P j) (trT (delta P i j) (tl P (i + 1))) := by
    obtain ⟨e, hpos, hbond⟩ := hP.1 i (by omega)
    have hout : OutputDir P i e.opposite := by
      refine ⟨hi.1, ?_⟩
      change (tl P (i + 1)).1 =
        Position.translate e.opposite.step (tl P i).1
      funext k
      have hk := congrFun hpos k
      simp only [Position.translate_apply, Direction.step_opposite, Pi.neg_apply] at hk ⊢
      omega
    have heopp : e.opposite = s.dir := outputDir_unique hout hi
    refine ⟨e, ?_, ?_⟩
    · funext k
      have hk := congrFun hpos k
      simp only [Position.translate_apply] at hk ⊢
      simp only [trT, delta, ps, Pi.add_apply, Pi.sub_apply] at hk ⊢
      omega
    · simp only [trT]
      rw [bondStrength] at hbond ⊢
      change 0 < S.glue.interactionLaw.strength
        (ty P (i + 1) e) (ty P j e.opposite)
      change 0 < S.glue.interactionLaw.strength
        (ty P (i + 1) e) (ty P i e.opposite) at hbond
      rw [heopp] at hbond ⊢
      rw [← hsame]
      exact hbond

  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
      by_cases htj : t < j
      · rw [pumpW_of_le P hij (by omega), pumpW_of_le P hij (by omega)]
        exact hP.1 t (by omega)
      · by_cases hteq : t = j
        · subst t
          have hnext :
              pumpW P i j (j + 1) = trT (delta P i j) (tl P (i + 1)) := by
            rw [show j + 1 = (i + 1) + (j - i) by omega,
              pumpW_period P hij (by omega), pumpW_of_le P hij (by omega)]
          rw [pumpW_of_le P hij le_rfl, hnext]
          exact hseam
        · have hjt : j < t := by omega
          let u := t - (j - i)
          have hiu : i < u := by
            dsimp [u]
            omega
          have hut : u < t := by
            dsimp [u]
            omega
          have hprev := ih u hut
          have htranslated := interacts_translate (delta P i j) hprev
          have hper0 := pumpW_period P hij (t := u) hiu
          have hper1 := pumpW_period P hij (t := u + 1) (by omega)
          rw [← hper0, ← hper1] at htranslated
          have hu0 : u + (j - i) = t := by
            dsimp [u]
            omega
          have hu1 : (u + 1) + (j - i) = t + 1 := by
            dsimp [u]
            omega
          rw [hu0, hu1] at htranslated
          exact htranslated

private theorem mem_pumpL_iff {P : List (PTile Label)} {i j n : ℕ}
    {a : PTile Label} :
    a ∈ pumpL P i j n ↔ ∃ t, t < n ∧ pumpW P i j t = a := by
  simp [pumpL]

private theorem pumpW_mem_pumpL {P : List (PTile Label)} {i j n t : ℕ}
    (ht : t < n) : pumpW P i j t ∈ pumpL P i j n :=
  (mem_pumpL_iff).2 ⟨t, ht, rfl⟩

/-- Up through `j+1`, the pumping has exactly the positions of `P`. -/
private theorem pump_base_pos {P : List (PTile Label)} {s : Side} {i j t : ℕ}
    (hij : i < j) (hi : OutputDir P i s.dir) (hj' : OutputDir P j s.dir)
    (ht : t < j + 2) :
    (pumpW P i j t).1 = ps P t := by
  by_cases hle : t ≤ j
  · rw [pumpW_of_le P hij hle]
    rfl
  · have ht' : t = j + 1 := by omega
    subst t
    exact pump_succ_pos hij hi hj'

/-- The first `j+2` pumped tiles grow, although the last tile type is translated
from `P_(i+1)` rather than copied from `P_(j+1)`. -/
private theorem pump_base_grows {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j : ℕ}
    (hG : GrowsFrom S S.seedState P) (hij : i < j)
    (hj : j + 1 < P.length) (hi : OutputDir P i s.dir)
    (hj' : OutputDir P j s.dir) (hg : SameGlueType P i j) :
    GrowsFrom S S.seedState (pumpL P i j (j + 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro t ht
      rw [pumpL_length] at ht
      rw [tl_pumpL P (by omega), tl_pumpL P ht]
      exact pump_chain hG.1 hij hj hi hj' hg t
    · intro u v hu hv huv
      rw [pumpL_length] at hu hv
      rw [ps_pumpL P hu, ps_pumpL P hv] at huv
      have hpu := pump_base_pos hij hi hj' hu
      have hpv := pump_base_pos hij hi hj' hv
      rw [hpu, hpv] at huv
      exact hG.1.2 u v (by omega) (by omega) huv
  · intro hnil
    have hlen : j + 2 = 0 := by
      simpa [pumpL_length] using congrArg List.length hnil
    omega
  · intro a ha
    rcases (mem_pumpL_iff).1 ha with ⟨t, ht, rfl⟩
    have htP : t < P.length := by omega
    have hmem : tl P t ∈ P := by
      have hx : P[t] ∈ P := List.getElem_mem htP
      simpa [tl, htP] using hx
    have hvac := hG.2.2.1 (tl P t) hmem
    have hpos := pump_base_pos hij hi hj' ht
    rw [hpos]
    simpa [ps] using hvac
  · rcases hG.2.2.2.1 with ⟨q, T, hq, hint⟩
    refine ⟨q, T, hq, ?_⟩
    rw [tl_pumpL P (by omega), pumpW_of_le P hij (by omega)]
    exact hint
  · intro a ha
    rcases (mem_pumpL_iff).1 ha with ⟨t, ht, rfl⟩
    exact pump_inventory hij hj hG.2.2.2.2 t

/-- Iterating the period law. -/
private theorem pumpW_iter {P : List (PTile Label)} {i j t : ℕ}
    (hij : i < j) (hit : i < t) :
    ∀ k, pumpW P i j (t + k * (j - i)) =
      trT (scaleV k (delta P i j)) (pumpW P i j t) := by
  intro k
  induction k with
  | zero => simp [scaleV_zero, trT_zero]
  | succ k ih =>
      have hper := pumpW_period P hij
        (t := t + k * (j - i)) (by omega)
      calc
        pumpW P i j (t + (k + 1) * (j - i)) =
            pumpW P i j ((t + k * (j - i)) + (j - i)) := by
              simp [Nat.add_mul, Nat.add_assoc]
        _ = trT (delta P i j) (pumpW P i j (t + k * (j - i))) := hper
        _ = trT (delta P i j)
              (trT (scaleV k (delta P i j)) (pumpW P i j t)) := by rw [ih]
        _ = trT (scaleV k (delta P i j) + delta P i j)
              (pumpW P i j t) := by rw [trT_trT]
        _ = trT (scaleV (k + 1) (delta P i j))
              (pumpW P i j t) := by rw [scaleV_succ]

private theorem zone_x_bounds (m : ℕ+) (N : ℕ) {p : MW17.Pos}
    (hp : p ∈ simulationZone m N) :
    -(m : ℤ) ≤ p 0 ∧ p 0 ≤ ((N : ℤ) + 3) * (m : ℤ) - 1 := by
  have hm : 0 < (m : ℤ) := by exact_mod_cast m.pos
  have hN : 0 ≤ (N : ℤ) := Int.natCast_nonneg N
  have hNm : 0 ≤ (N : ℤ) * (m : ℤ) := mul_nonneg hN hm.le
  have hN3m : 0 ≤ ((N : ℤ) + 3) * (m : ℤ) :=
    mul_nonneg (by omega) hm.le
  simp only [simulationZone, Set.mem_setOf_eq] at hp
  rcases hp with hp | hp | hp
  · constructor
    · nlinarith [hp.1]
    · nlinarith [hp.2.1]
  · constructor
    · exact hp.1
    · nlinarith [hp.2.1, hN3m]
  · constructor
    · nlinarith [hp.1, hNm, hm]
    · exact hp.2.1

/-- A zone point at or above row `2m` must be in the vertical strip `C`. -/
private theorem zone_high_C (m : ℕ+) (N : ℕ) {p : MW17.Pos}
    (hp : p ∈ simulationZone m N) (hh : 2 * (m : ℤ) ≤ p 1) :
    (N : ℤ) * (m : ℤ) ≤ p 0 ∧
      p 0 ≤ ((N : ℤ) + 3) * (m : ℤ) - 1 ∧ 0 ≤ p 1 := by
  have hm : 0 < (m : ℤ) := by exact_mod_cast m.pos
  simp only [simulationZone, Set.mem_setOf_eq] at hp
  rcases hp with hp | hp | hp
  · exfalso
    nlinarith [hp.2.2.2]
  · exfalso
    nlinarith [hp.2.2.2]
  · exact hp

/-- If the next prefix fails while the previous one grows, then the new tile
hits the seed or repeats a previous pumped position. -/
private theorem first_failure_contact {S : System 2 Label}
    {P : List (PTile Label)} {i j n : ℕ}
    (hn : 0 < n)
    (hchain : ∀ t, Interacts S (pumpW P i j t) (pumpW P i j (t + 1)))
    (hinv : ∀ t, (pumpW P i j t).2 ∈ S.tileSet)
    (hG : GrowsFrom S S.seedState (pumpL P i j n))
    (hfail : ¬ GrowsFrom S S.seedState (pumpL P i j (n + 1))) :
    S.seed (pumpW P i j n).1 ≠ none ∨
      ∃ u, u < n ∧ (pumpW P i j u).1 = (pumpW P i j n).1 := by
  classical
  by_cases hs : S.seed (pumpW P i j n).1 ≠ none
  · exact Or.inl hs
  · apply Or.inr
    by_contra hc
    have hsnone : S.seed (pumpW P i j n).1 = none := by
      by_contra hne
      exact hs hne
    have hno : ∀ u, u < n →
        (pumpW P i j u).1 ≠ (pumpW P i j n).1 := by
      intro u hu heq
      exact hc ⟨u, hu, heq⟩
    apply hfail
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro t ht
        rw [pumpL_length] at ht
        rw [tl_pumpL P (by omega), tl_pumpL P ht]
        exact hchain t
      · intro u v hu hv huv
        rw [pumpL_length] at hu hv
        rw [ps_pumpL P hu, ps_pumpL P hv] at huv
        by_cases hu0 : u < n
        · by_cases hv0 : v < n
          · apply hG.1.2 u v
            · simpa [pumpL_length] using hu0
            · simpa [pumpL_length] using hv0
            · rw [ps_pumpL P hu0, ps_pumpL P hv0]
              exact huv
          · have hvn : v = n := by omega
            subst v
            exact (hno u hu0 huv).elim
        · by_cases hv0 : v < n
          · have hun : u = n := by omega
            subst u
            exact (hno v hv0 huv.symm).elim
          · omega
    · intro hnil
      have hlen : n + 1 = 0 := by
        simpa [pumpL_length] using congrArg List.length hnil
      omega
    · intro a ha
      rcases (mem_pumpL_iff).1 ha with ⟨t, ht, rfl⟩
      by_cases htn : t < n
      · exact hG.2.2.1 _ (pumpW_mem_pumpL htn)
      · have htn' : t = n := by omega
        subst t
        change S.seed (pumpW P i j n).1 = none
        exact hsnone
    · rcases hG.2.2.2.1 with ⟨q, T, hq, hint⟩
      refine ⟨q, T, hq, ?_⟩
      have h0n : tl (pumpL P i j n) 0 = pumpW P i j 0 :=
        tl_pumpL P hn
      have h0s : tl (pumpL P i j (n + 1)) 0 = pumpW P i j 0 :=
        tl_pumpL P (by omega)
      rw [h0s, ← h0n]
      exact hint
    · intro a ha
      rcases (mem_pumpL_iff).1 ha with ⟨t, ht, rfl⟩
      exact hinv t

/-- A collision of the failing tile with a pumped tile after `j` translates
back one period and contradicts simplicity of the retained prefix. -/
private theorem collision_index_le_j {S : System 2 Label}
    {P : List (PTile Label)} {i j n u : ℕ}
    (hij : i < j)
    (hG : GrowsFrom S S.seedState (pumpL P i j n))
    (hu : u < n)
    (hpos : (pumpW P i j u).1 = (pumpW P i j n).1) :
    u ≤ j := by
  by_contra huj
  have hju : j < u := by omega
  let u' := u - (j - i)
  let n' := n - (j - i)
  have hiu' : i < u' := by
    dsimp [u']
    omega
  have hin' : i < n' := by
    dsimp [n']
    omega
  have huper := pumpW_period P hij (t := u') hiu'
  have hnper := pumpW_period P hij (t := n') hin'
  have huIndex : u' + (j - i) = u := by
    dsimp [u']
    omega
  have hnIndex : n' + (j - i) = n := by
    dsimp [n']
    omega
  rw [huIndex] at huper
  rw [hnIndex] at hnper
  have hprev : (pumpW P i j u').1 = (pumpW P i j n').1 := by
    funext k
    have huK := congrFun (congrArg (fun a : PTile Label => a.1) huper) k
    have hnK := congrFun (congrArg (fun a : PTile Label => a.1) hnper) k
    have hpK := congrFun hpos k
    simp only [trT, Pi.add_apply] at huK hnK
    omega
  have hu'n : u' < n := by
    dsimp [u']
    omega
  have hn'n : n' < n := by
    dsimp [n']
    omega
  have hidx := hG.1.2 u' n'
    (by simpa [pumpL_length] using hu'n)
    (by simpa [pumpL_length] using hn'n)
    (by
      rw [ps_pumpL P hu'n, ps_pumpL P hn'n]
      exact hprev)
  dsimp [u', n'] at hidx
  omega

/-- Steps P1-P3. -/
theorem pump_stop {S : System 2 Label} (m : ℕ+) (N : ℕ)
    {P : List (PTile Label)} {s : Side} {i j : ℕ}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hP : HSuccessful S m P) (hpair : Lemma58Pair S m P s i j) :
    (∃ Q : List (PTile Label), GrowsFrom S S.seedState Q ∧
      ∃ a ∈ Q, a.1 ∉ simulationZone m N) ∨
    ∃ n, j + 2 ≤ n ∧ GrowsFrom S S.seedState (pumpL P i j n) ∧
      ¬ GrowsFrom S S.seedState (pumpL P i j (n + 1)) ∧
      (∀ t, t < n → (pumpW P i j t).1 1 < hHeight m) ∧
      Interacts S (pumpW P i j (n - 1)) (pumpW P i j n) ∧
      (pumpW P i j n).2 ∈ S.tileSet ∧
      (S.seed (pumpW P i j n).1 ≠ none ∨
        ∃ u, u ≤ j ∧ ps P u = (pumpW P i j n).1) ∧
      ∀ u v, u < n → v < n →
        (pumpW P i j u).1 = (pumpW P i j v).1 → u = v := by
  classical
  rcases hpair with ⟨hij, hjGlue, hleft, hsep, hvi, hvj, hg, hdy⟩
  have hj : j + 1 < P.length := hjGlue
  have hi : OutputDir P i s.dir := hvi.2
  have hj' : OutputDir P j s.dir := hvj.2
  have hG : GrowsFrom S S.seedState P := hP.1
  have hchain : ∀ t,
      Interacts S (pumpW P i j t) (pumpW P i j (t + 1)) :=
    pump_chain hG.1 hij hj hi hj' hg
  have hinv : ∀ t, (pumpW P i j t).2 ∈ S.tileSet :=
    fun t => pump_inventory hij hj hG.2.2.2.2 t
  have hbase : GrowsFrom S S.seedState (pumpL P i j (j + 2)) :=
    pump_base_grows hG hij hj hi hj' hg

  by_cases hPzone : ∀ a ∈ P, a.1 ∈ simulationZone m N
  · by_cases htail : ∀ k,
        GrowsFrom S S.seedState (pumpL P i j (j + 3 + k))
    · let t0 := i + 1 + (N + 2) * (j - i)
      have htwod : 2 * (j - i) ≤ (N + 2) * (j - i) := by
        rw [Nat.add_mul]
        omega
      have hlen : j + 3 ≤ t0 + 1 := by
        dsimp [t0]
        omega
      have hGQ : GrowsFrom S S.seedState (pumpL P i j (t0 + 1)) := by
        have hh := htail (t0 + 1 - (j + 3))
        have heq : j + 3 + (t0 + 1 - (j + 3)) = t0 + 1 := by omega
        rw [heq] at hh
        exact hh
      have hiter := pumpW_iter (P := P) hij (t := i + 1) (by omega) (N + 2)
      rw [pumpW_of_le P hij (t := i + 1) (by omega)] at hiter
      have hx0 := congrFun (congrArg (fun a : PTile Label => a.1) hiter) 0
      simp only [trT, scaleV, Pi.add_apply] at hx0
      have hx : (pumpW P i j t0).1 0 =
          ps P (i + 1) 0 + ((N + 2 : ℕ) : ℤ) * delta P i j 0 := by
        dsimp [t0]
        simpa [ps] using hx0
      have hiP : i + 1 < P.length := by omega
      have himem : tl P (i + 1) ∈ P := by
        have hh : P[i + 1] ∈ P := List.getElem_mem hiP
        simpa [tl, hiP] using hh
      have hz0 := zone_x_bounds m N (hPzone (tl P (i + 1)) himem)
      have hps : ps P (i + 1) 0 = (tl P (i + 1)).1 0 := rfl
      have hout : (pumpW P i j t0).1 ∉ simulationZone m N := by
        intro hz
        have hzt := zone_x_bounds m N hz
        have hm : 0 < (m : ℤ) := by exact_mod_cast m.pos
        have hN : 0 ≤ (N : ℤ) := Int.natCast_nonneg N
        have hNm : 0 ≤ (N : ℤ) * (m : ℤ) := mul_nonneg hN hm.le
        have hKcast : ((N + 2 : ℕ) : ℤ) = (N : ℤ) + 2 := by omega
        have hKnonneg : 0 ≤ ((N + 2 : ℕ) : ℤ) := by positivity
        cases s with
        | plus =>
            simp only at hsep
            have hdx : 3 * (m : ℤ) ≤ delta P i j 0 := by
              simpa [delta] using hsep.2
            have hmul := mul_le_mul_of_nonneg_left hdx hKnonneg
            rw [hKcast] at hx hmul
            nlinarith [hz0.1, hzt.2, hmul, hNm]
        | minus =>
            simp only at hsep
            have hdx : delta P i j 0 ≤ -(3 * (m : ℤ)) := by
              have hh := hsep.2
              simp only [delta, Pi.sub_apply] at hh ⊢
              omega
            have hmul := mul_le_mul_of_nonneg_left hdx hKnonneg
            rw [hKcast] at hx hmul
            nlinarith [hz0.2, hzt.1, hmul, hNm]
      exact Or.inl ⟨pumpL P i j (t0 + 1), hGQ,
        pumpW P i j t0, pumpW_mem_pumpL (Nat.lt_succ_self t0), hout⟩
    · push_neg at htail
      let k : ℕ := Nat.find htail
      have hkfail :
          ¬ GrowsFrom S S.seedState (pumpL P i j (j + 3 + k)) := by
        dsimp [k]
        exact Nat.find_spec htail
      have hkgood : GrowsFrom S S.seedState (pumpL P i j (j + 2 + k)) := by
        by_cases hk0 : k = 0
        · simpa [hk0] using hbase
        · have hprevNot :
              ¬ (¬ GrowsFrom S S.seedState
                (pumpL P i j (j + 3 + (k - 1)))) := by
            apply Nat.find_min htail
            change k - 1 < k
            omega
          have hprev : GrowsFrom S S.seedState
              (pumpL P i j (j + 3 + (k - 1))) :=
            Classical.not_not.mp hprevNot
          have hkeq : j + 2 + k = j + 3 + (k - 1) := by omega
          rw [hkeq]
          exact hprev
      let n := j + 2 + k
      have hnGrow : GrowsFrom S S.seedState (pumpL P i j n) := by
        simpa [n] using hkgood
      have hnFail : ¬ GrowsFrom S S.seedState (pumpL P i j (n + 1)) := by
        have hneq : n + 1 = j + 3 + k := by dsimp [n]; omega
        rw [hneq]
        exact hkfail

      by_cases hlow : ∀ t, t < n →
          (pumpW P i j t).1 1 < hHeight m
      · have hchainFail :
            Interacts S (pumpW P i j (n - 1)) (pumpW P i j n) := by
          have hh := hchain (n - 1)
          have heq : (n - 1) + 1 = n := by
            dsimp [n]
            omega
          rw [heq] at hh
          exact hh
        have hcontact0 := first_failure_contact
          (S := S) (P := P) (i := i) (j := j) (n := n)
          (by dsimp [n]; omega) hchain hinv hnGrow hnFail
        have hcontact : S.seed (pumpW P i j n).1 ≠ none ∨
            ∃ u, u ≤ j ∧ ps P u = (pumpW P i j n).1 := by
          rcases hcontact0 with hs | ⟨u, hu, hpos⟩
          · exact Or.inl hs
          · have huj := collision_index_le_j hij hnGrow hu hpos
            right
            refine ⟨u, huj, ?_⟩
            have hqu := pumpW_of_le P hij huj
            rw [hqu] at hpos
            simpa [ps] using hpos
        have hsimple : ∀ u v, u < n → v < n →
            (pumpW P i j u).1 = (pumpW P i j v).1 → u = v := by
          intro u v hu hv huv
          apply hnGrow.1.2 u v
          · simpa [pumpL_length] using hu
          · simpa [pumpL_length] using hv
          · rw [ps_pumpL P hu, ps_pumpL P hv]
            exact huv
        exact Or.inr ⟨n, by dsimp [n]; omega, hnGrow, hnFail, hlow,
          hchainFail, hinv n, hcontact, hsimple⟩
      · push_neg at hlow
        rcases hlow with ⟨t, htn, hth⟩
        have hjt : j < t := by
          by_contra hjt'
          have htj : t ≤ j := by omega
          have hq := pumpW_of_le P hij htj
          rw [hq] at hth
          change hHeight m ≤ ps P t 1 at hth
          have htP : t < P.length := by omega
          have hle := MW17.F9.height_le S m hbelow hP t htP
          have heq : ps P t 1 = hHeight m := by omega
          have hlast := (hP.2 t htP).1 heq
          omega
        let r := t - (j - i)
        have hir : i < r := by
          dsimp [r]
          omega
        have hrn : r < n := by
          dsimp [r]
          omega
        have hper := pumpW_period P hij (t := r) hir
        have hrIndex : r + (j - i) = t := by
          dsimp [r]
          omega
        rw [hrIndex] at hper
        have hy := congrFun (congrArg (fun a : PTile Label => a.1) hper) 1
        have hx := congrFun (congrArg (fun a : PTile Label => a.1) hper) 0
        simp only [trT, Pi.add_apply] at hy hx
        have hm : 0 < (m : ℤ) := by exact_mod_cast m.pos
        have hth10 : 10 * (m : ℤ) ≤ (pumpW P i j t).1 1 := by
          simpa [hHeight] using hth
        have hdyU : delta P i j 1 ≤ 3 * (m : ℤ) := by
          have hh := (abs_le.mp hdy).2
          simpa [delta] using hh
        have htHigh : 2 * (m : ℤ) ≤ (pumpW P i j t).1 1 := by
          nlinarith
        have hrHigh : 2 * (m : ℤ) ≤ (pumpW P i j r).1 1 := by
          nlinarith [hy, hdyU]
        by_cases hzt : (pumpW P i j t).1 ∈ simulationZone m N
        · by_cases hzr : (pumpW P i j r).1 ∈ simulationZone m N
          · have hCt := zone_high_C m N hzt htHigh
            have hCr := zone_high_C m N hzr hrHigh
            exfalso
            cases s with
            | plus =>
                simp only at hsep
                have hdx : 3 * (m : ℤ) ≤ delta P i j 0 := by
                  simpa [delta] using hsep.2
                nlinarith [hCr.1, hCt.2.1, hx, hdx]
            | minus =>
                simp only at hsep
                have hdx : delta P i j 0 ≤ -(3 * (m : ℤ)) := by
                  have hh := hsep.2
                  simp only [delta, Pi.sub_apply] at hh ⊢
                  omega
                nlinarith [hCt.1, hCr.2.1, hx, hdx]
          · exact Or.inl ⟨pumpL P i j n, hnGrow,
              pumpW P i j r, pumpW_mem_pumpL hrn, hzr⟩
        · exact Or.inl ⟨pumpL P i j n, hnGrow,
            pumpW P i j t, pumpW_mem_pumpL htn, hzt⟩
  · push_neg at hPzone
    rcases hPzone with ⟨a, ha, hout⟩
    exact Or.inl ⟨P, hG, a, ha, hout⟩

end MW17.PumpStop

end

/- Lemmas.F12LeafP4 -/

section

namespace MW17.LeafP4

open Tile Tile.ATAM MW17 MW17.Pump MW17.PumpStop

open Tile.Geometry

variable {Label : Type*} [DecidableEq Label]

/-- Everything the earlier steps give at P4. `n` is the stopping index. -/
structure P4Data (S : System 2 Label) (m : ℕ+) (P : List (PTile Label)) (s : Side)
    (i j n : ℕ) : Prop where
  hP : HSuccessful S m P
  hvis : VisibleOnEllIn S m P s
  pair : Lemma58Pair S m P s i j
  hn : j + 2 ≤ n
  grows : GrowsFrom S S.seedState (pumpL P i j n)
  low : ∀ t, t < n → (pumpW P i j t).1 1 < hHeight m
  chain : ∀ t, Interacts S (pumpW P i j t) (pumpW P i j (t + 1))
  inv : (pumpW P i j n).2 ∈ S.tileSet
  stop : S.seed (pumpW P i j n).1 ≠ none ∨
    ∃ u, u ≤ j ∧ ps P u = (pumpW P i j n).1
  simple : ∀ u v, u < n → v < n →
    (pumpW P i j u).1 = (pumpW P i j v).1 → u = v
  visI : Visible (pumpL P i j n) i
  visJ : Visible (pumpL P i j n) j
  same : SameVisibleGlueOnEll S m (pumpL P i j n) P

/-- The branch of the leaf. -/
def branchD (P : List (PTile Label)) (i j n : ℕ) : List (PTile Label) :=
  (pumpL P i j (n + 1)).drop (j + 1)

private theorem tl_eq_of_take_eq
    {P Q : List (PTile Label)} {n k : ℕ}
    (h : P.take n = Q.take n) (hk : k < n) :
    tl P k = tl Q k := by
  have h' := congrArg
    (fun L : List (PTile Label) => L.getD k default) h
  simpa [tl, List.getD, List.getElem?_take_of_lt hk] using h'

private theorem tl_drop (L : List (PTile Label)) (r k : ℕ) :
    tl (L.drop r) k = tl L (r + k) := by
  simp [tl, List.getD, List.getElem?_drop]

private theorem exists_index_tl_of_mem {L : List (PTile Label)} {a : PTile Label}
    (ha : a ∈ L) : ∃ t, t < L.length ∧ tl L t = a := by
  rw [List.mem_iff_getElem] at ha
  rcases ha with ⟨t, ht, hta⟩
  refine ⟨t, ht, ?_⟩
  simpa [tl, ht] using hta

private theorem pumpL_succ (P : List (PTile Label)) (i j n : ℕ) :
    pumpL P i j (n + 1) = pumpL P i j n ++ [pumpW P i j n] := by
  simp [pumpL, List.range_succ]

private theorem pumpL_take (P : List (PTile Label)) (i j : ℕ)
    {a b : ℕ} (hab : a ≤ b) :
    (pumpL P i j b).take a = pumpL P i j a := by
  simp only [pumpL, ← List.map_take, List.take_range, Nat.min_eq_left hab]

private theorem pumpL_small_eq_take (P : List (PTile Label)) {i j : ℕ}
    (hij : i < j) (hjP : j + 1 < P.length) :
    pumpL P i j (j + 1) = P.take (j + 1) := by
  apply List.ext_getElem
  · simp [pumpL_length, Nat.min_eq_left (by omega : j + 1 ≤ P.length)]
  · intro k hk₁ hk₂
    have hk : k ≤ j := by
      simpa [pumpL_length] using hk₁
    have hkP : k < P.length := by omega
    have hl : (pumpL P i j (j + 1))[k] = pumpW P i j k := by
      simp [pumpL]
    have hr : (P.take (j + 1))[k] = tl P k := by
      simp [tl, hk, hkP]
    rw [hl, hr]
    exact pumpW_of_le P hij hk

private theorem pumpL_prefix (P : List (PTile Label)) {i j N : ℕ}
    (hij : i < j) (hjP : j + 1 < P.length) (hN : j + 1 ≤ N) :
    (pumpL P i j N).take (j + 1) = P.take (j + 1) := by
  rw [pumpL_take P i j hN, pumpL_small_eq_take P hij hjP]

private theorem mid2_pumpL_eq {P : List (PTile Label)} {i j N t : ℕ}
    (ht : t + 1 < N) :
    mid2 (pumpL P i j N) t =
      (pumpW P i j t).1 + (pumpW P i j (t + 1)).1 := by
  rw [mid2,
    ps_pumpL P (i := i) (j := j) (n := N) (t := t) (by omega),
    ps_pumpL P (i := i) (j := j) (n := N) (t := t + 1) ht]

private theorem tl_branchD {P : List (PTile Label)} {i j n a : ℕ}
    (ha : j + 1 + a < n + 1) :
    tl (branchD P i j n) a = pumpW P i j (j + 1 + a) := by
  rw [branchD, tl_drop]
  exact tl_pumpL P (i := i) (j := j) (n := n + 1)
    (t := j + 1 + a) ha

private theorem branchD_length (P : List (PTile Label)) (i j n : ℕ) :
    (branchD P i j n).length = n - j := by
  simp [branchD, pumpL_length]

private theorem branchD_dropLast {P : List (PTile Label)} {i j n : ℕ}
    (hjn : j + 1 ≤ n) :
    (branchD P i j n).dropLast = (pumpL P i j n).drop (j + 1) := by
  rw [branchD, pumpL_succ]
  rw [List.drop_append_of_le_length (by simpa [pumpL_length] using hjn)]
  rw [List.dropLast_append_of_ne_nil
    (by simp : [pumpW P i j n] ≠ [])]
  simp

private theorem pumpW_mem_pumpL {P : List (PTile Label)} {i j n t : ℕ}
    (ht : t < n) : pumpW P i j t ∈ pumpL P i j n := by
  have hlt : t < (pumpL P i j n).length := by
    rw [pumpL_length]; exact ht
  have hm : (pumpL P i j n)[t] ∈ pumpL P i j n :=
    List.getElem_mem hlt
  have hm' : tl (pumpL P i j n) t ∈ pumpL P i j n := by
    simpa [tl, pumpL_length, ht] using hm
  rw [tl_pumpL P (i := i) (j := j) (n := n) (t := t) ht] at hm'
  exact hm'

private theorem agreed_prefix_of_append_take {α : Type*}
    (A D R : List α) {a : ℕ} (ha : a ≤ D.length) :
    (A ++ D.take a ++ R).take (A.length + a) =
      (A ++ D).take (A.length + a) := by
  have hlen : (D.take a).length = a := by
    simp [List.length_take, Nat.min_eq_left ha]
  calc
    (A ++ D.take a ++ R).take (A.length + a)
        = A ++ D.take a := by
            rw [show A.length + a = (A ++ D.take a).length by simp [hlen]]
            exact List.take_append_length
    _ = (A ++ D).take (A.length + a) := by
          symm
          simpa using (List.take_length_add_append (l₁ := A) (l₂ := D) a)

private theorem visibleGlueOn_row_eq {Q : List (PTile Label)} {x2 : ℤ} {v w : ℕ}
    (hv : VisibleGlueOn Q x2 v) (hw : VisibleGlueOn Q x2 w) :
    mid2 Q v 1 = mid2 Q w 1 := by
  by_cases hvw : v = w
  · subst w
    rfl
  · have h₁ := hv.2.2 w hw.1 (fun h => hvw h.symm) hw.2.1
    have h₂ := hw.2.2 v hv.1 hvw hv.2.1
    omega

private theorem same_visible_of_prefix_no_lower
    {S : System 2 Label} {m : ℕ+} {P H : List (PTile Label)} {j v : ℕ}
    (hHlen : j + 1 ≤ H.length)
    (hpre : H.take (j + 1) = P.take (j + 1))
    (hvP : VisibleGlueOn P (ell2 S m) v)
    (hvj : v + 1 ≤ j)
    (hnlower : ¬ LowerVisibleGlueOnEll S m H P) :
    SameVisibleGlueOnEll S m H P := by
  classical
  have htv : tl H v = tl P v :=
    tl_eq_of_take_eq hpre (by omega)
  have htv₁ : tl H (v + 1) = tl P (v + 1) :=
    tl_eq_of_take_eq hpre (by omega)
  have hmid : mid2 H v = mid2 P v := by
    simp only [mid2, ps]
    rw [htv, htv₁]
  have hvH : HasGlue H v := by
    unfold HasGlue
    omega
  have hvx : mid2 H v 0 = ell2 S m := by
    rw [hmid]
    exact hvP.2.1
  have hvlt : v < H.length := by
    unfold HasGlue at hvH
    omega
  let I : Finset ℕ :=
    (Finset.range H.length).filter
      (fun r => HasGlue H r ∧ mid2 H r 0 = ell2 S m)
  have hvI : v ∈ I := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr hvlt, ⟨hvH, hvx⟩⟩
  obtain ⟨r, hrI, hrmin⟩ :=
    I.exists_min_image (fun r => mid2 H r 1) ⟨v, hvI⟩
  have hrPair := (Finset.mem_filter.mp hrI).2
  have hrHas : HasGlue H r := hrPair.1
  have hrx : mid2 H r 0 = ell2 S m := hrPair.2
  have hrVisible : VisibleGlueOn H (ell2 S m) r := by
    refine ⟨hrHas, hrx, ?_⟩
    intro w hw hwr hwx
    have hwI : w ∈ I := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_, ⟨hw, hwx⟩⟩
      unfold HasGlue at hw
      omega
    have hminw := hrmin w hwI
    omega
  by_cases hlow : mid2 H r 1 < mid2 P v 1
  · exfalso
    apply hnlower
    refine ⟨r, hrVisible, ?_⟩
    intro w hwP
    have hrow := visibleGlueOn_row_eq hvP hwP
    omega
  · have hminv := hrmin v hvI
    have hvrow : mid2 H v 1 = mid2 P v 1 := congrFun hmid 1
    have hrrow : mid2 H r 1 = mid2 H v 1 := by omega
    have hvVisible : VisibleGlueOn H (ell2 S m) v := by
      refine ⟨hvH, hvx, ?_⟩
      intro w hw hwv hwx
      have hwI : w ∈ I := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_range.mpr ?_, ⟨hw, hwx⟩⟩
        unfold HasGlue at hw
        omega
      have hminw := hrmin w hwI
      intro hwbelow
      omega
    exact ⟨v, hvP, hvVisible⟩

private theorem turn_index_ge
    {S : System 2 Label} {s : Side} {Q E : List (PTile Label)} {r b : ℕ}
    (hagree : Q.take (b + 1) = E.take (b + 1))
    (hturn : match s with
      | .plus => RightTurnAt S E r (tl Q (r + 1))
      | .minus => LeftTurnAt S E r (tl Q (r + 1))) :
    b ≤ r := by
  by_contra hbi
  have hs : tl Q (r + 1) = tl E (r + 1) :=
    tl_eq_of_take_eq hagree (by omega)
  cases s with
  | plus =>
      change RightTurnAt S E r (tl Q (r + 1)) at hturn
      rcases hturn with ⟨_, _, _, _, hstrict⟩
      rw [hs] at hstrict
      simpa [ps] using hstrict
  | minus =>
      change LeftTurnAt S E r (tl Q (r + 1)) at hturn
      rcases hturn with ⟨_, _, _, _, hstrict⟩
      rw [hs] at hstrict
      simpa [ps] using hstrict

private theorem turn_reference_bound
    {S : System 2 Label} {s : Side} {Q E : List (PTile Label)} {r : ℕ}
    (hturn : match s with
      | .plus => RightTurnAt S E r (tl Q (r + 1))
      | .minus => LeftTurnAt S E r (tl Q (r + 1))) :
    r + 1 < E.length := by
  cases s with
  | plus => exact hturn.2.1
  | minus => exact hturn.2.1

private theorem stopped_ne_after
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} {s : Side}
    {i j n t : ℕ} (h : P4Data S m P s i j n)
    (hjt : j < t) (htn : t < n) :
    (pumpW P i j n).1 ≠ (pumpW P i j t).1 := by
  intro heq
  have hij := h.pair.1
  rcases h.stop with hseed | ⟨u, huj, hu⟩
  · have hmem : pumpW P i j t ∈ pumpL P i j n :=
      pumpW_mem_pumpL htn
    have hvac := h.grows.2.2.1 _ hmem
    change S.seed (pumpW P i j t).1 = none at hvac
    rw [← heq] at hvac
    exact hseed hvac
  · have huq : pumpW P i j u = tl P u :=
      pumpW_of_le P hij huj
    have heq' : (pumpW P i j u).1 = (pumpW P i j t).1 := by
      rw [huq]
      change ps P u = (pumpW P i j t).1
      exact hu.trans heq
    have hut := h.simple u t (by omega) htn heq'
    omega

private theorem delta_x_ne
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} {s : Side}
    {i j n : ℕ} (h : P4Data S m P s i j n) :
    delta P i j 0 ≠ 0 := by
  intro hz
  have hm : (0 : ℤ) < (m : ℤ) := by
    exact_mod_cast m.property
  have hz' : ps P j 0 - ps P i 0 = 0 := by
    simpa [delta] using hz
  cases s with
  | plus =>
      have hsep := h.pair.2.2.2.1.2
      omega
  | minus =>
      have hsep := h.pair.2.2.2.1.2
      omega

private theorem nowhere_pumpL
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} {s : Side}
    {i j n : ℕ} (h : P4Data S m P s i j n) :
    NowhereHSuccessful m (pumpL P i j n) := by
  intro a ha
  rcases exists_index_tl_of_mem ha with ⟨t, ht, hta⟩
  rw [pumpL_length] at ht
  rw [← hta, tl_pumpL P (i := i) (j := j) (n := n) (t := t) ht]
  exact ne_of_lt (h.low t ht)

theorem take_append_branch {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} {s : Side} {i j n : ℕ}
    (h : P4Data S m P s i j n) :
    P.take (j + 1) ++ branchD P i j n = pumpL P i j (n + 1) ∧
      P.take (j + 1) ++ (branchD P i j n).dropLast = pumpL P i j n := by
  have hij := h.pair.1
  have hjP := h.pair.2.1
  have hn := h.hn
  have hpre₁ := pumpL_prefix P hij hjP (N := n + 1) (by omega)
  have hpre₀ := pumpL_prefix P hij hjP (N := n) (by omega)
  constructor
  · rw [← hpre₁]
    simpa [branchD] using
      (List.take_append_drop (j + 1) (pumpL P i j (n + 1)))
  · rw [branchD_dropLast (P := P) (i := i) (j := j) (n := n) (by omega)]
    rw [← hpre₀]
    exact List.take_append_drop (j + 1) (pumpL P i j n)

/-- The reference never steps back onto the cell two steps earlier. -/
theorem no_backstep {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} {s : Side} {i j n : ℕ}
    (h : P4Data S m P s i j n) :
    ∀ t, t + 2 < n + 1 →
      (pumpW P i j (t + 2)).1 ≠ (pumpW P i j t).1 := by
  intro t ht heq
  have hij := h.pair.1
  have hn := h.hn
  by_cases hlt : t + 2 < n
  · have hidx := h.simple (t + 2) t hlt (by omega) heq
    omega
  · have htn : t + 2 = n := by omega
    by_cases hjt : j < t
    · have hne := stopped_ne_after h hjt (by omega)
      apply hne
      simpa [htn] using heq
    · have htj : t = j := by omega
      subst t
      have hnEq : n = j + 2 := by omega
      by_cases hd₁ : j = i + 1
      · have hd : j - i = 1 := by omega
        have hp₁ := pumpW_period P hij (t := j) hij
        have hp₂ : pumpW P i j (j + 2) = trT (delta P i j) (pumpW P i j (j + 1)) := by
          have := pumpW_period P hij (t := j + 1) (by omega)
          rwa [hd] at this
        rw [hd] at hp₁
        have hx₁ := congrArg (fun a : PTile Label => a.1 0) hp₁
        have hx₂ := congrArg (fun a : PTile Label => a.1 0) hp₂
        simp only [trT, Pi.add_apply] at hx₁ hx₂
        have hex := congrFun heq 0
        apply delta_x_ne h
        omega
      · have hij₂ : i + 2 ≤ j := by omega
        have hp := pumpW_period P hij (t := i + 2) (by omega)
        rw [show i + 2 + (j - i) = j + 2 by omega] at hp
        have hpPos := congrArg (fun a : PTile Label => a.1) hp
        simp only [trT] at hpPos
        have hpi := pumpW_period_i P hij
        rw [show i + (j - i) = j by omega] at hpi
        have heqi :
            (pumpW P i j (i + 2)).1 = (pumpW P i j i).1 := by
          funext k
          have hpk := congrFun hpPos k
          have hpik := congrFun hpi k
          have hek := congrFun heq k
          simp only [Pi.add_apply] at hpk hpik
          omega
        have hidx := h.simple (i + 2) i (by omega) (by omega) heqi
        omega

/-- R6 at P4: the omitted edge does not hide glue `j`. -/
theorem full_visible {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} {s : Side} {i j n : ℕ}
    (h : P4Data S m P s i j n) :
    Visible (pumpL P i j (n + 1)) j := by
  have hij := h.pair.1
  have hn := h.hn
  rcases h.visJ with ⟨hjGlue, hjHoriz, hjClear⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [HasGlue, pumpL_length] using
      (show j + 1 < n + 1 by omega)
  · have hnew :
        ps (pumpL P i j (n + 1)) (j + 1) 1 =
          ps (pumpL P i j (n + 1)) j 1 := by
      rw [
        ps_pumpL P (i := i) (j := j) (n := n + 1) (t := j + 1) (by omega),
        ps_pumpL P (i := i) (j := j) (n := n + 1) (t := j) (by omega)]
      rw [
        ps_pumpL P (i := i) (j := j) (n := n) (t := j + 1) (by omega),
        ps_pumpL P (i := i) (j := j) (n := n) (t := j) (by omega)] at hjHoriz
      exact hjHoriz
    exact hnew
  · intro k hkGlue hkj hbad
    have hkN : k + 1 < n + 1 := by
      simpa [HasGlue, pumpL_length] using hkGlue
    by_cases hkOld : k + 1 < n
    · have hkGlueOld : HasGlue (pumpL P i j n) k := by
        simpa [HasGlue, pumpL_length] using hkOld
      apply hjClear k hkGlueOld hkj
      rw [
        mid2_pumpL_eq (P := P) (i := i) (j := j) (N := n) (t := k) hkOld,
        mid2_pumpL_eq (P := P) (i := i) (j := j) (N := n) (t := j) (by omega)]
      rw [
        mid2_pumpL_eq (P := P) (i := i) (j := j) (N := n + 1) (t := k) hkN,
        mid2_pumpL_eq (P := P) (i := i) (j := j) (N := n + 1) (t := j)
          (by omega)] at hbad
      exact hbad
    · have hkEq : k = n - 1 := by omega
      subst k
      let r := n - 1 - (j - i)
      have hdle : j - i ≤ n - 1 := by omega
      have hradd : r + (j - i) = n - 1 := by
        dsimp [r]
        omega
      have hr₁add : r + 1 + (j - i) = n := by
        dsimp [r]
        omega
      have hir : i < r := by
        dsimp [r]
        omega
      have hrn : r + 1 < n := by
        dsimp [r]
        omega
      have hpR := pumpW_period P hij (t := r) hir
      rw [hradd] at hpR
      have hpR₁ := pumpW_period P hij (t := r + 1) (by omega)
      rw [hr₁add] at hpR₁
      have hpI := pumpW_period_i P hij
      rw [show i + (j - i) = j by omega] at hpI
      have hpI₁ := pumpW_period P hij (t := i + 1) (by omega)
      rw [show i + 1 + (j - i) = j + 1 by omega] at hpI₁
      have hR0 := congrArg (fun a : PTile Label => a.1 0) hpR
      have hR1 := congrArg (fun a : PTile Label => a.1 1) hpR
      have hR₁0 := congrArg (fun a : PTile Label => a.1 0) hpR₁
      have hR₁1 := congrArg (fun a : PTile Label => a.1 1) hpR₁
      have hI0 := congrFun hpI 0
      have hI1 := congrFun hpI 1
      have hI₁0 := congrArg (fun a : PTile Label => a.1 0) hpI₁
      have hI₁1 := congrArg (fun a : PTile Label => a.1 1) hpI₁
      simp only [trT, Pi.add_apply] at hR0 hR1 hR₁0 hR₁1 hI₁0 hI₁1
      simp only [Pi.add_apply] at hI0 hI1
      rw [
        mid2_pumpL_eq (P := P) (i := i) (j := j) (N := n + 1) (t := n - 1)
          (by omega),
        mid2_pumpL_eq (P := P) (i := i) (j := j) (N := n + 1) (t := j)
          (by omega)] at hbad
      rw [show n - 1 + 1 = n by omega] at hbad
      simp only [Pi.add_apply] at hbad
      have hbadOld :
          mid2 (pumpL P i j n) r 0 = mid2 (pumpL P i j n) i 0 ∧
            mid2 (pumpL P i j n) r 1 ≤ mid2 (pumpL P i j n) i 1 := by
        rw [
          mid2_pumpL_eq (P := P) (i := i) (j := j) (N := n) (t := r) hrn,
          mid2_pumpL_eq (P := P) (i := i) (j := j) (N := n) (t := i)
            (by omega)]
        constructor
        · simp only [Pi.add_apply]
          have hb := hbad.1
          omega
        · simp only [Pi.add_apply]
          have hb := hbad.2
          omega
      have hrGlue : HasGlue (pumpL P i j n) r := by
        simpa [HasGlue, pumpL_length] using hrn
      exact (h.visI.2.2 r hrGlue (by omega)) hbadOld

/-- The leaf: an empty family gives the branch with all its fields. -/
theorem leaf {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} {s : Side}
    {i j n : ℕ}
    (h : P4Data S m P s i j n)
    (hempty : ∀ (H : List (PTile Label)) (r : ℕ), HSuccessful S m H → j < r →
      r + 1 ≤ n → r + 1 < H.length →
      H.take (r + 1) = (pumpL P i j (n + 1)).take (r + 1) →
      (match s with
        | .plus => RightTurnAt S (pumpL P i j (n + 1)) r (tl H (r + 1))
        | .minus => LeftTurnAt S (pumpL P i j (n + 1)) r (tl H (r + 1))) →
      Visible H j → SameVisibleGlueOnEll S m H P → False) :
    let D := branchD P i j n
    EnclosingBranch S m P j D ∧
      NowhereHSuccessful m (P.take (j + 1) ++ D.dropLast) ∧
      SameVisibleGlueOnEll S m (P.take (j + 1) ++ D.dropLast) P ∧
      (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
        HSuccessful S m (P.take (j + 1) ++ D.take (a + 1) ++ Rp) →
        TurnsFrom S s (P.take (j + 1) ++ D.take (a + 1) ++ Rp)
          (P.take (j + 1) ++ D) →
        ¬ Visible (P.take (j + 1) ++ D.take (a + 1) ++ Rp) j ∨
          LowerVisibleGlueOnEll S m
            (P.take (j + 1) ++ D.take (a + 1) ++ Rp) P) ∧
      Visible (P.take (j + 1) ++ D) j := by
  classical
  let D := branchD P i j n
  change EnclosingBranch S m P j D ∧
    NowhereHSuccessful m (P.take (j + 1) ++ D.dropLast) ∧
    SameVisibleGlueOnEll S m (P.take (j + 1) ++ D.dropLast) P ∧
    (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
      HSuccessful S m (P.take (j + 1) ++ D.take (a + 1) ++ Rp) →
      TurnsFrom S s (P.take (j + 1) ++ D.take (a + 1) ++ Rp)
        (P.take (j + 1) ++ D) →
      ¬ Visible (P.take (j + 1) ++ D.take (a + 1) ++ Rp) j ∨
        LowerVisibleGlueOnEll S m
          (P.take (j + 1) ++ D.take (a + 1) ++ Rp) P) ∧
    Visible (P.take (j + 1) ++ D) j
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  have hn := h.hn
  have hfull : P.take (j + 1) ++ D = pumpL P i j (n + 1) := by
    simpa [D] using (take_append_branch h).1
  have hret : P.take (j + 1) ++ D.dropLast = pumpL P i j n := by
    simpa [D] using (take_append_branch h).2
  have hDlen : D.length = n - j := by
    simpa [D] using branchD_length P i j n
  have hDtwo : 2 ≤ D.length := by omega
  have hDne : D ≠ [] := by
    intro hnil
    rw [hnil] at hDlen
    simp at hDlen
    omega
  have hDtl : ∀ a, a < D.length →
      tl D a = pumpW P i j (j + 1 + a) := by
    intro a ha
    have hidx : j + 1 + a < n + 1 := by
      rw [hDlen] at ha
      omega
    simpa [D] using
      (tl_branchD (P := P) (i := i) (j := j) (n := n) (a := a) hidx)
  have hDps : ∀ a, a < D.length →
      ps D a = (pumpW P i j (j + 1 + a)).1 := by
    intro a ha
    change (tl D a).1 = _
    rw [hDtl a ha]
  have hDpath : IsPath S D := by
    constructor
    · intro a ha
      have ha₀ : a < D.length := by omega
      have ha₁ : a + 1 < D.length := ha
      rw [hDtl a ha₀, hDtl (a + 1) ha₁]
      simpa [Nat.add_assoc] using h.chain (j + 1 + a)
    · intro a b ha hb heq
      rw [hDps a ha, hDps b hb] at heq
      have haLe : j + 1 + a ≤ n := by
        rw [hDlen] at ha
        omega
      have hbLe : j + 1 + b ≤ n := by
        rw [hDlen] at hb
        omega
      by_cases haN : j + 1 + a < n
      · by_cases hbN : j + 1 + b < n
        · have hab := h.simple (j + 1 + a) (j + 1 + b) haN hbN heq
          omega
        · have hbEq : j + 1 + b = n := by omega
          have hne := stopped_ne_after h (t := j + 1 + a) (by omega) haN
          exfalso
          apply hne
          rw [← hbEq]
          exact heq.symm
      · have haEq : j + 1 + a = n := by omega
        by_cases hbN : j + 1 + b < n
        · have hne := stopped_ne_after h (t := j + 1 + b) (by omega) hbN
          exfalso
          apply hne
          rw [← haEq]
          exact heq
        · omega
  have hDinv : ∀ a ∈ D, a.2 ∈ S.tileSet := by
    intro a ha
    rcases exists_index_tl_of_mem ha with ⟨r, hr, hra⟩
    rw [← hra, hDtl r hr]
    by_cases hrN : j + 1 + r < n
    · exact h.grows.2.2.2.2 _ (pumpW_mem_pumpL hrN)
    · have hrEq : j + 1 + r = n := by
        rw [hDlen] at hr
        omega
      simpa [hrEq] using h.inv
  have hbranch : EnclosingBranch S m P j D := by
    refine ⟨h.hP, ?_, hjP, hDne, hDpath, hDinv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases h.hvis with ⟨v, hv, _⟩
      refine ⟨v, hv, ?_⟩
      have hvi := h.pair.2.2.1 v hv
      omega
    · intro t ht
      have ht' : t + 2 < n + 1 := by
        rw [hfull, pumpL_length] at ht
        exact ht
      rw [hfull]
      rw [
        ps_pumpL P (i := i) (j := j) (n := n + 1) (t := t + 2) ht',
        ps_pumpL P (i := i) (j := j) (n := n + 1) (t := t) (by omega)]
      exact no_backstep h t ht'
    · rw [hret]
      exact h.grows
    · have h0 : 0 < D.length := by omega
      rw [hDps 0 h0]
      exact pump_succ_pos hij h.pair.2.2.2.2.1.2 h.pair.2.2.2.2.2.1.2
    · have h0 : 0 < D.length := by omega
      rw [hDtl 0 h0]
      simpa [pumpW_of_le P hij (show j ≤ j from le_rfl)] using h.chain j
    · rw [hret]
      exact h.visJ
    · have hlastLt : D.length - 1 < D.length := by omega
      have hlast := hDps (D.length - 1) hlastLt
      have hlastIdx : j + 1 + (D.length - 1) = n := by
        rw [hDlen]
        omega
      rw [hlastIdx] at hlast
      rcases h.stop with hseed | ⟨u, huj, hu⟩
      · left
        left
        rw [hlast]
        exact hseed
      · left
        right
        refine ⟨tl P u, ?_, ?_⟩
        · rw [List.mem_take_iff_getElem]
          refine ⟨u, ?_, ?_⟩
          · simp [Nat.min_eq_left (by omega : j + 1 ≤ P.length)]
            omega
          · simp [tl, show u < P.length by omega]
        · change ps P u = ps D (D.length - 1)
          rw [hlast]
          exact hu
  refine ⟨hbranch, ?_, ?_, ?_, ?_⟩
  · rw [hret]
    exact nowhere_pumpL h
  · rw [hret]
    exact h.same
  · intro Rp a ha hHs hturn
    let H := P.take (j + 1) ++ D.take (a + 1) ++ Rp
    change ¬ Visible H j ∨ LowerVisibleGlueOnEll S m H P
    change HSuccessful S m H at hHs
    change TurnsFrom S s H (P.take (j + 1) ++ D) at hturn
    by_cases hvis : Visible H j
    · right
      by_contra hLower
      have hA : (P.take (j + 1)).length = j + 1 := by
        simp [Nat.min_eq_left (by omega : j + 1 ≤ P.length)]
      have hHlen : j + 1 ≤ H.length := by
        dsimp [H]
        simp [hA]
      have hHP : H.take (j + 1) = P.take (j + 1) := by
        calc
          H.take (j + 1) = H.take (P.take (j + 1)).length := by rw [hA]
          _ = P.take (j + 1) := by simp [H]
      have hagree₀ := agreed_prefix_of_append_take
        (P.take (j + 1)) D Rp (a := a + 1) (by omega)
      have hagree :
          H.take ((j + 1 + a) + 1) =
            (P.take (j + 1) ++ D).take ((j + 1 + a) + 1) := by
        dsimp [H]
        simpa [hA, Nat.add_assoc] using hagree₀
      have hagreeRef := hagree
      rw [hfull] at hagreeRef
      rw [hfull] at hturn
      rcases hturn with ⟨r, hrH, hrPrefix, hrTurn⟩
      have hri : j + 1 + a ≤ r := turn_index_ge hagreeRef hrTurn
      have hrRef := turn_reference_bound hrTurn
      have hrLe : r + 1 ≤ n := by
        simpa [pumpL_length] using (show r + 1 < n + 1 by
          simpa [pumpL_length] using hrRef)
      rcases h.hvis with ⟨v, hvP, _⟩
      have hvj : v + 1 ≤ j := by
        have hvi := h.pair.2.2.1 v hvP
        omega
      have hsameH : SameVisibleGlueOnEll S m H P :=
        same_visible_of_prefix_no_lower hHlen hHP hvP hvj hLower
      exact hempty H r hHs (by omega) hrLe hrH hrPrefix
        (by cases s <;> exact hrTurn) hvis hsameH
    · exact Or.inl hvis
  · rw [hfull]
    exact full_visible h

end MW17.LeafP4

end

/- Lemmas.F12Turns -/

section

namespace MW17.Turns

open Tile Tile.ATAM MW17

variable {Label : Type*} [DecidableEq Label]

/-- Turn of side s. -/
def TurnAt (S : System 2 Label) (s : Side)
    (W : List (PTile Label)) (i : ℕ) (x : PTile Label) : Prop :=
  match s with
  | .plus => RightTurnAt S W i x
  | .minus => LeftTurnAt S W i x

private theorem take_eq_of_take_eq
    {P Q : List (PTile Label)} {n m : ℕ}
    (h : P.take n = Q.take n) (hm : m ≤ n) :
    P.take m = Q.take m := by
  have h' := congrArg (fun L : List (PTile Label) => L.take m) h
  simpa [List.take_take, Nat.min_eq_left hm] using h'

private theorem tl_eq_of_take_eq
    {P Q : List (PTile Label)} {n k : ℕ}
    (h : P.take n = Q.take n) (hk : k < n) :
    tl P k = tl Q k := by
  have h' := congrArg
    (fun L : List (PTile Label) => L.getD k default) h
  simpa [tl, List.getD, List.getElem?_take_of_lt hk] using h'

private theorem ps_eq_of_take_eq
    {P Q : List (PTile Label)} {n k : ℕ}
    (h : P.take n = Q.take n) (hk : k < n) :
    ps P k = ps Q k := by
  exact congrArg Prod.fst (tl_eq_of_take_eq h hk)

private theorem turnAt_length
    {S : System 2 Label} {s : Side}
    {W : List (PTile Label)} {i : ℕ} {x : PTile Label}
    (h : TurnAt S s W i x) : i + 1 < W.length := by
  cases s with
  | plus => exact h.2.1
  | minus => exact h.2.1

/-- Transfer a turn along an identical prefix, including its proposed
successor's position. The tile type of the proposed successor does not
matter to the ordering, while the appended actual tile must remain the
same and its path condition comes from the original turn. -/
private theorem turnAt_transfer
    {S : System 2 Label} {s : Side}
    {V W : List (PTile Label)} {i : ℕ} {x : PTile Label}
    (hpre : V.take (i + 1) = W.take (i + 1))
    (hprev : ps V (i - 1) = ps W (i - 1))
    (hcur : ps V i = ps W i)
    (hnext : ps V (i + 1) = ps W (i + 1))
    (hlen : i + 1 < V.length)
    (ht : TurnAt S s W i x) :
    TurnAt S s V i x := by
  cases s with
  | plus =>
      change RightTurnAt S W i x at ht
      change RightTurnAt S V i x
      rcases ht with ⟨hi, _, hpath, hpos, hstrict⟩
      refine ⟨hi, hlen, ?_, ?_, ?_⟩
      · simpa only [hpre] using hpath
      · simpa only [hprev, hcur, hnext] using hpos
      · simpa only [hprev, hcur, hnext] using hstrict
  | minus =>
      change LeftTurnAt S W i x at ht
      change LeftTurnAt S V i x
      rcases ht with ⟨hi, _, hpath, hpos, hstrict⟩
      refine ⟨hi, hlen, ?_, ?_, ?_⟩
      · simpa only [hpre] using hpath
      · simpa only [hprev, hcur, hnext] using hpos
      · simpa only [hprev, hcur, hnext] using hstrict

/-- Composition at a common departure index. The strict inequalities in
the tau ordering compose, with the path condition supplied by the second
turn and the reference prefix supplied by the first agreement. -/
private theorem turnAt_comp_same
    {S : System 2 Label} {s : Side}
    {W1 W2 W3 : List (PTile Label)} {i : ℕ}
    (hpre : W2.take (i + 1) = W1.take (i + 1))
    (h12 : TurnAt S s W1 i (tl W2 (i + 1)))
    (h23 : TurnAt S s W2 i (tl W3 (i + 1))) :
    TurnAt S s W1 i (tl W3 (i + 1)) := by
  have hprev : ps W2 (i - 1) = ps W1 (i - 1) :=
    ps_eq_of_take_eq hpre (by omega)
  have hcur : ps W2 i = ps W1 i :=
    ps_eq_of_take_eq hpre (by omega)
  cases s with
  | plus =>
      change RightTurnAt S W1 i (tl W2 (i + 1)) at h12
      change RightTurnAt S W2 i (tl W3 (i + 1)) at h23
      change RightTurnAt S W1 i (tl W3 (i + 1))
      rcases h12 with ⟨hi, hlen, _, hpos12, hstrict12⟩
      rcases h23 with ⟨_, _, hpath23, _, hstrict23⟩
      rw [hprev, hcur] at hstrict23
      refine ⟨hi, hlen, ?_, hpos12, ?_⟩
      · simpa only [hpre] using hpath23
      · exact lt_trans hstrict12 hstrict23
  | minus =>
      change LeftTurnAt S W1 i (tl W2 (i + 1)) at h12
      change LeftTurnAt S W2 i (tl W3 (i + 1)) at h23
      change LeftTurnAt S W1 i (tl W3 (i + 1))
      rcases h12 with ⟨hi, hlen, _, _, hstrict12⟩
      rcases h23 with ⟨_, _, hpath23, hpos23, hstrict23⟩
      rw [hprev, hcur] at hpos23 hstrict23
      refine ⟨hi, hlen, ?_, hpos23, ?_⟩
      · simpa only [hpre] using hpath23
      · exact lt_trans hstrict23 hstrict12

/-- S18: the composition lemma. -/
theorem compose {S : System 2 Label} {s : Side}
    {W1 W2 W3 : List (PTile Label)} {a b : ℕ}
    (hb : b + 1 < W2.length)
    (h12 : W2.take (b + 1) = W1.take (b + 1))
    (t12 : TurnAt S s W1 b (tl W2 (b + 1)))
    (ha : a + 1 < W3.length)
    (h23 : W3.take (a + 1) = W2.take (a + 1))
    (t23 : TurnAt S s W2 a (tl W3 (a + 1))) :
    min a b + 1 < W1.length ∧ min a b + 1 < W3.length ∧
      W3.take (min a b + 1) = W1.take (min a b + 1) ∧
      TurnAt S s W1 (min a b) (tl W3 (min a b + 1)) := by
  rcases lt_trichotomy a b with hab | hab | hba
  · -- a < b: W2 and W1 agree even at the proposed successor a+1.
    have hmin : min a b = a :=
      Nat.min_eq_left (by omega)
    rw [hmin]
    have hlen1 : a + 1 < W1.length := by
      have hlenb := turnAt_length t12
      omega
    have hpre : W1.take (a + 1) = W2.take (a + 1) :=
      (take_eq_of_take_eq h12 (by omega)).symm
    have hpre2 : W1.take (a + 2) = W2.take (a + 2) :=
      (take_eq_of_take_eq h12 (by omega)).symm
    have hprev : ps W1 (a - 1) = ps W2 (a - 1) :=
      ps_eq_of_take_eq hpre2 (by omega)
    have hcur : ps W1 a = ps W2 a :=
      ps_eq_of_take_eq hpre2 (by omega)
    have hnext : ps W1 (a + 1) = ps W2 (a + 1) :=
      ps_eq_of_take_eq hpre2 (by omega)
    refine ⟨hlen1, ha, ?_, ?_⟩
    · exact h23.trans hpre.symm
    · exact turnAt_transfer hpre hprev hcur hnext hlen1 t23
  · -- a = b: compose the two strict inequalities in the same tau.
    subst a
    have hlen1 : b + 1 < W1.length :=
      turnAt_length t12
    have hpre : W3.take (b + 1) = W1.take (b + 1) :=
      h23.trans h12
    have hturn : TurnAt S s W1 b (tl W3 (b + 1)) :=
      turnAt_comp_same h12 t12 t23
    simpa using
      (show b + 1 < W1.length ∧ b + 1 < W3.length ∧
          W3.take (b + 1) = W1.take (b + 1) ∧
          TurnAt S s W1 b (tl W3 (b + 1))
        from ⟨hlen1, ha, hpre, hturn⟩)
  · -- b < a: W3 already contains W2's first departing successor.
    have hmin : min a b = b :=
      Nat.min_eq_right (by omega)
    rw [hmin]
    have hlen1 : b + 1 < W1.length :=
      turnAt_length t12
    have hlen3 : b + 1 < W3.length := by omega
    have hpre : W3.take (b + 1) = W2.take (b + 1) :=
      take_eq_of_take_eq h23 (by omega)
    have hpre2 : W3.take (b + 2) = W2.take (b + 2) :=
      take_eq_of_take_eq h23 (by omega)
    have hsucc : tl W3 (b + 1) = tl W2 (b + 1) :=
      tl_eq_of_take_eq hpre2 (by omega)
    refine ⟨hlen1, hlen3, hpre.trans h12, ?_⟩
    simpa only [hsucc] using t12

/-- TurnsFrom is transitive. -/
theorem turnsFrom_trans {S : System 2 Label} {s : Side}
    {A B C : List (PTile Label)}
    (h1 : TurnsFrom S s B A)
    (h2 : TurnsFrom S s C B) :
    TurnsFrom S s C A := by
  rcases h1 with ⟨b, hb, h12, t12⟩
  rcases h2 with ⟨a, ha, h23, t23⟩
  have ht12 : TurnAt S s A b (tl B (b + 1)) := by
    cases s <;> simpa [TurnAt] using t12
  have ht23 : TurnAt S s B a (tl C (a + 1)) := by
    cases s <;> simpa [TurnAt] using t23
  obtain ⟨_, hc, hp, ht⟩ :=
    compose (S := S) (s := s) (W1 := A) (W2 := B) (W3 := C)
      (a := a) (b := b) hb h12 ht12 ha h23 ht23
  refine ⟨min a b, hc, hp, ?_⟩
  cases s <;> simpa [TurnAt] using ht

theorem turnsFrom_irrefl {S : System 2 Label} {s : Side}
    (A : List (PTile Label)) :
    ¬ TurnsFrom S s A A := by
  intro h
  rcases h with ⟨i, _, _, ht⟩
  cases s with
  | plus =>
      change RightTurnAt S A i (tl A (i + 1)) at ht
      rcases ht with ⟨_, _, _, _, hstrict⟩
      simpa [ps] using hstrict
  | minus =>
      change LeftTurnAt S A i (tl A (i + 1)) at ht
      rcases ht with ⟨_, _, _, _, hstrict⟩
      simpa [ps] using hstrict

/-- A finite nonempty family has a member from which no other member turns. -/
theorem exists_latest {S : System 2 Label} {s : Side}
    {F : Set (List (PTile Label))}
    (hfin : F.Finite) (hne : F.Nonempty) :
    ∃ A ∈ F, ∀ H ∈ F, ¬ TurnsFrom S s H A := by
  classical
  -- The induction is a finite strict-order maximality argument. It avoids
  -- choosing a new comparison order on tile types.
  have aux :
      ∀ t : Finset (List (PTile Label)),
        t.Nonempty → ∃ A ∈ t, ∀ H ∈ t, ¬ TurnsFrom S s H A := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        intro ht
        rcases ht with ⟨x, hx⟩
        simp at hx
    | @insert x t hx ih =>
        intro _
        by_cases ht : t.Nonempty
        · obtain ⟨y, hy, hymax⟩ := ih ht
          by_cases hxy : TurnsFrom S s x y
          · refine ⟨x, Finset.mem_insert_self x t, ?_⟩
            intro z hz hzx
            rcases Finset.mem_insert.mp hz with hzeq | hz
            · rw [hzeq] at hzx
              exact turnsFrom_irrefl (S := S) (s := s) x hzx
            · exact hymax z hz (turnsFrom_trans hxy hzx)
          · refine ⟨y, Finset.mem_insert_of_mem hy, ?_⟩
            intro z hz hzy
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hxy hzy
            · exact hymax z hz hzy
        · refine ⟨x, Finset.mem_insert_self x t, ?_⟩
          intro z hz hzx
          rcases Finset.mem_insert.mp hz with hzeq | hz
          · rw [hzeq] at hzx
            exact turnsFrom_irrefl (S := S) (s := s) x hzx
          · exact (ht ⟨z, hz⟩).elim
  have hne' : hfin.toFinset.Nonempty := by
    rcases hne with ⟨x, hx⟩
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  obtain ⟨x, hx, hmax⟩ := aux hfin.toFinset hne'
  refine ⟨x, hfin.mem_toFinset.mp hx, ?_⟩
  intro y hy
  exact hmax y (hfin.mem_toFinset.mpr hy)

/-- Where a turn can occur for a word that agrees with the reference through b:
not before b. -/
theorem turn_index_ge {S : System 2 Label} {s : Side}
    {E Q : List (PTile Label)} {b i : ℕ}
    (hagree : Q.take (b + 1) = E.take (b + 1))
    (hb : b < Q.length) (hbE : b < E.length)
    (hi : i + 1 < Q.length)
    (hti : TurnAt S s E i (tl Q (i + 1))) :
    b ≤ i := by
  by_contra hbi
  have hs : tl Q (i + 1) = tl E (i + 1) :=
    tl_eq_of_take_eq hagree (by omega)
  cases s with
  | plus =>
      change RightTurnAt S E i (tl Q (i + 1)) at hti
      rcases hti with ⟨_, _, _, _, hstrict⟩
      rw [hs] at hstrict
      simpa [ps] using hstrict
  | minus =>
      change LeftTurnAt S E i (tl Q (i + 1)) at hti
      rcases hti with ⟨_, _, _, _, hstrict⟩
      rw [hs] at hstrict
      simpa [ps] using hstrict

end MW17.Turns

end

/- Lemmas.F12LeafP8 -/

section

namespace MW17.LeafP8

open Tile Tile.ATAM MW17 MW17.Pump MW17.PumpStop MW17.Turns

open Tile.Geometry

variable {Label : Type*} [DecidableEq Label]

/-- The backward translate of the tail of `A` after `j`. -/
def back (P A : List (PTile Label)) (i j : ℕ) : List (PTile Label) :=
  (A.drop (j + 1)).map (trT (ps P i - ps P j))

/-- Everything the earlier steps give at P8a. `L` kept tiles, the next one fails. -/
structure P8Data (S : System 2 Label) (m : ℕ+) (P A : List (PTile Label))
    (s : Side) (i j L : ℕ) : Prop where
  hP : HSuccessful S m P
  hvis : VisibleOnEllIn S m P s
  pair : Lemma58Pair S m P s i j
  hA : HSuccessful S m A
  agreeA : A.take (j + 2) = pumpL P i j (j + 2)
  visA : Visible A j
  sameA : SameVisibleGlueOnEll S m A P
  hL1 : 1 ≤ L
  hL : L + 1 ≤ (back P A i j).length
  grows : GrowsFrom S S.seedState
    (P.take (i + 1) ++ (back P A i j).take L)
  low : NowhereHSuccessful m
    (P.take (i + 1) ++ (back P A i j).take L)
  same : SameVisibleGlueOnEll S m
    (P.take (i + 1) ++ (back P A i j).take L) P
  visI : Visible (P.take (i + 1) ++ (back P A i j).take L) i
  stop : (S.seed (tl (back P A i j) L).1 ≠ none ∨
            ∃ a ∈ P.take (i + 1) ++ (back P A i j).take L,
              a.1 = (tl (back P A i j) L).1) ∨
          (mid2 (P.take (i + 1) ++ (back P A i j).take (L + 1))
              (i + L) 0 = ell2 S m ∧
            ∀ u, HasGlue P u → mid2 P u 0 = ell2 S m →
              mid2 (P.take (i + 1) ++ (back P A i j).take (L + 1))
                (i + L) 1 < mid2 P u 1)

def branchD (P A : List (PTile Label)) (i j L : ℕ) : List (PTile Label) :=
  (back P A i j).take (L + 1)

private theorem tl_eq_of_take_eq
    {P Q : List (PTile Label)} {n k : ℕ}
    (h : P.take n = Q.take n) (hk : k < n) :
    tl P k = tl Q k := by
  have h' := congrArg
    (fun R : List (PTile Label) => R.getD k default) h
  simpa [tl, List.getD, List.getElem?_take_of_lt hk] using h'

private theorem tl_drop (R : List (PTile Label)) (r k : ℕ) :
    tl (R.drop r) k = tl R (r + k) := by
  simp [tl, List.getD, List.getElem?_drop]

private theorem tl_map_of_lt
    (f : PTile Label → PTile Label) (R : List (PTile Label)) {k : ℕ}
    (hk : k < R.length) :
    tl (R.map f) k = f (tl R k) := by
  simp [tl, List.getD, hk]

private theorem tl_take_of_lt (R : List (PTile Label)) {n k : ℕ}
    (hk : k < n) :
    tl (R.take n) k = tl R k := by
  simp [tl, List.getD, List.getElem?_take_of_lt hk]

private theorem ps_take_of_lt (R : List (PTile Label)) {n k : ℕ}
    (hk : k < n) :
    ps (R.take n) k = ps R k := by
  exact congrArg Prod.fst (tl_take_of_lt R hk)

private theorem tl_take_append_left
    (P Q : List (PTile Label)) {k t : ℕ}
    (hk : k ≤ P.length) (ht : t < k) :
    tl (P.take k ++ Q) t = tl P t := by
  have hlen : (P.take k).length = k := by
    simp [Nat.min_eq_left hk]
  have htake : (P.take k ++ Q).take k = P.take k := List.take_left' hlen
  exact tl_eq_of_take_eq htake ht

private theorem ps_take_append_left
    (P Q : List (PTile Label)) {k t : ℕ}
    (hk : k ≤ P.length) (ht : t < k) :
    ps (P.take k ++ Q) t = ps P t := by
  exact congrArg Prod.fst (tl_take_append_left P Q hk ht)

private theorem tl_take_append_right
    (P Q : List (PTile Label)) {k t : ℕ}
    (hk : k ≤ P.length) :
    tl (P.take k ++ Q) (k + t) = tl Q t := by
  have hlen : (P.take k).length = k := by
    simp [Nat.min_eq_left hk]
  have hdrop : (P.take k ++ Q).drop k = Q := by
    rw [← hlen]
    simp
  have hd := tl_drop (P.take k ++ Q) k t
  rw [hdrop] at hd
  exact hd.symm

private theorem ps_take_append_right
    (P Q : List (PTile Label)) {k t : ℕ}
    (hk : k ≤ P.length) :
    ps (P.take k ++ Q) (k + t) = ps Q t := by
  exact congrArg Prod.fst (tl_take_append_right P Q hk)

private theorem mid2_eq_of_take_eq
    {P Q : List (PTile Label)} {n t : ℕ}
    (h : P.take n = Q.take n) (ht : t + 1 < n) :
    mid2 P t = mid2 Q t := by
  unfold mid2 ps
  rw [tl_eq_of_take_eq h (by omega), tl_eq_of_take_eq h ht]

private theorem exists_index_tl_of_mem
    {R : List (PTile Label)} {a : PTile Label} (ha : a ∈ R) :
    ∃ t, t < R.length ∧ tl R t = a := by
  rw [List.mem_iff_getElem] at ha
  rcases ha with ⟨t, ht, hta⟩
  refine ⟨t, ht, ?_⟩
  simpa [tl, ht] using hta

private theorem dropLast_take {α : Type*} (R : List α) (k : ℕ)
    (hk : k ≤ R.length) :
    (R.take k).dropLast = R.take (k - 1) := by
  rw [List.dropLast_eq_take, List.take_take, List.length_take]
  congr 1
  omega

private theorem visibleGlueOn_row_eq
    {Q : List (PTile Label)} {x2 : ℤ} {v w : ℕ}
    (hv : VisibleGlueOn Q x2 v) (hw : VisibleGlueOn Q x2 w) :
    mid2 Q v 1 = mid2 Q w 1 := by
  by_cases hvw : v = w
  · subst w
    rfl
  · have h₁ := hv.2.2 w hw.1 (fun h => hvw h.symm) hw.2.1
    have h₂ := hw.2.2 v hv.1 hvw hv.2.1
    omega

/-- If the old lowest crossing occurs in a shared prefix and the new path has no
strictly lower visible crossing, that old crossing is visible in both paths. -/
private theorem same_visible_of_prefix_no_lower
    {S : System 2 Label} {m : ℕ+} {P H : List (PTile Label)}
    {j v : ℕ}
    (hHlen : j + 1 ≤ H.length)
    (hpre : H.take (j + 1) = P.take (j + 1))
    (hvP : VisibleGlueOn P (ell2 S m) v)
    (hvj : v + 1 ≤ j)
    (hnlower : ¬ LowerVisibleGlueOnEll S m H P) :
    SameVisibleGlueOnEll S m H P := by
  classical
  have htv : tl H v = tl P v :=
    tl_eq_of_take_eq hpre (by omega)
  have htv₁ : tl H (v + 1) = tl P (v + 1) :=
    tl_eq_of_take_eq hpre (by omega)
  have hmid : mid2 H v = mid2 P v := by
    simp only [mid2, ps]
    rw [htv, htv₁]
  have hvH : HasGlue H v := by
    unfold HasGlue
    omega
  have hvx : mid2 H v 0 = ell2 S m := by
    rw [hmid]
    exact hvP.2.1
  have hvlt : v < H.length := by
    unfold HasGlue at hvH
    omega
  let I : Finset ℕ :=
    (Finset.range H.length).filter
      (fun r => HasGlue H r ∧ mid2 H r 0 = ell2 S m)
  have hvI : v ∈ I := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr hvlt, ⟨hvH, hvx⟩⟩
  obtain ⟨r, hrI, hrmin⟩ :=
    I.exists_min_image (fun r => mid2 H r 1) ⟨v, hvI⟩
  have hrPair := (Finset.mem_filter.mp hrI).2
  have hrHas : HasGlue H r := hrPair.1
  have hrx : mid2 H r 0 = ell2 S m := hrPair.2
  have hrVisible : VisibleGlueOn H (ell2 S m) r := by
    refine ⟨hrHas, hrx, ?_⟩
    intro w hw hwr hwx
    have hwI : w ∈ I := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_, ⟨hw, hwx⟩⟩
      unfold HasGlue at hw
      omega
    have hminw := hrmin w hwI
    omega
  by_cases hlow : mid2 H r 1 < mid2 P v 1
  · exfalso
    apply hnlower
    refine ⟨r, hrVisible, ?_⟩
    intro w hwP
    have hrow := visibleGlueOn_row_eq hvP hwP
    omega
  · have hminv := hrmin v hvI
    have hvrow : mid2 H v 1 = mid2 P v 1 := congrFun hmid 1
    have hrrow : mid2 H r 1 = mid2 H v 1 := by omega
    have hvVisible : VisibleGlueOn H (ell2 S m) v := by
      refine ⟨hvH, hvx, ?_⟩
      intro w hw hwv hwx
      have hwI : w ∈ I := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_range.mpr ?_, ⟨hw, hwx⟩⟩
        unfold HasGlue at hw
        omega
      have hminw := hrmin w hwI
      intro hwbelow
      omega
    exact ⟨v, hvP, hvVisible⟩

private theorem back_length (P A : List (PTile Label)) (i j : ℕ) :
    (back P A i j).length = A.length - (j + 1) := by
  simp [back]

private theorem back_source_bound
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L t : ℕ} (h : P8Data S m P A s i j L)
    (ht : t < (back P A i j).length) :
    j + 1 + t < A.length := by
  rw [back_length] at ht
  omega

private theorem tl_back
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L t : ℕ} (h : P8Data S m P A s i j L)
    (ht : t < (back P A i j).length) :
    tl (back P A i j) t =
      trT (ps P i - ps P j) (tl A (j + 1 + t)) := by
  unfold back at ht ⊢
  have ht' : t < (A.drop (j + 1)).length := by
    simpa using ht
  rw [tl_map_of_lt _ _ ht', tl_drop]

private theorem ps_back
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L t : ℕ} (h : P8Data S m P A s i j L)
    (ht : t < (back P A i j).length) :
    ps (back P A i j) t =
      ps A (j + 1 + t) + (ps P i - ps P j) := by
  change (tl (back P A i j) t).1 = _
  rw [tl_back h ht]
  rfl

private theorem tl_A_eq_pump
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L t : ℕ} (h : P8Data S m P A s i j L)
    (ht : t < j + 2) :
    tl A t = pumpW P i j t := by
  have heq : tl (A.take (j + 2)) t = tl (pumpL P i j (j + 2)) t := by
    rw [h.agreeA]
  rw [tl_take_of_lt A ht,
    tl_pumpL P (i := i) (j := j) (n := j + 2) (t := t) ht] at heq
  exact heq

private theorem A_j_tile
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    tl A j = tl P j := by
  rw [tl_A_eq_pump h (by omega), pumpW_of_le P h.pair.1 le_rfl]

private theorem A_succ_tile
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    tl A (j + 1) = trT (delta P i j) (tl P (i + 1)) := by
  have hL := h.hL
  have hL1 := h.hL1
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  have hp := pumpW_period P h.pair.1 (t := i + 1) (by omega)
  rw [show i + 1 + (j - i) = j + 1 by omega] at hp
  rw [tl_A_eq_pump h (by omega), hp,
    pumpW_of_le P h.pair.1 (by omega)]

private theorem back_head_tile
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    tl (back P A i j) 0 = tl P (i + 1) := by
  have hL := h.hL
  have hL1 := h.hL1
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  have h0 : 0 < (back P A i j).length := by omega
  have hcancel : delta P i j + (ps P i - ps P j) = 0 := by
    funext q
    simp only [delta, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
    omega
  rw [tl_back h h0, A_succ_tile h, trT_trT, hcancel, trT_zero]

/-- `back` is a path of inventory tiles that never steps back. -/
theorem back_path
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    IsPath S (back P A i j) ∧
      (∀ a ∈ back P A i j, a.2 ∈ S.tileSet) := by
  have hL := h.hL
  have hL1 := h.hL1
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  have hApath := h.hA.1.1
  constructor
  · constructor
    · intro t ht
      have ht0 : t < (back P A i j).length := by omega
      have ht1 : t + 1 < (back P A i j).length := ht
      rw [tl_back h ht0, tl_back h ht1]
      apply interacts_translate (ps P i - ps P j)
      have hsrc : j + 1 + t + 1 < A.length := by
        have := back_source_bound h ht1
        omega
      simpa [Nat.add_assoc] using hApath.1 (j + 1 + t) hsrc
    · intro a b ha hb heq
      change (tl (back P A i j) a).1 =
        (tl (back P A i j) b).1 at heq
      rw [tl_back h ha, tl_back h hb] at heq
      have hpos : ps A (j + 1 + a) = ps A (j + 1 + b) := by
        funext q
        have hq := congrFun heq q
        simp only [trT, Pi.add_apply] at hq
        exact add_right_cancel hq
      have haA := back_source_bound h ha
      have hbA := back_source_bound h hb
      have hab := hApath.2 (j + 1 + a) (j + 1 + b) haA hbA hpos
      omega
  · intro a ha
    have ha' : a ∈ (A.drop (j + 1)).map
        (trT (ps P i - ps P j)) := by
      simpa [back] using ha
    rcases List.mem_map.mp ha' with ⟨b, hb, rfl⟩
    have hbinv := h.hA.1.2.2.2.2 b (List.mem_of_mem_drop hb)
    simpa [trT] using hbinv

private theorem isPath_take
    {S : System 2 Label} {Q : List (PTile Label)}
    (hQ : IsPath S Q) (n : ℕ) : IsPath S (Q.take n) := by
  constructor
  · intro t ht
    have htN : t + 1 < n := by
      simp only [List.length_take] at ht
      omega
    have htQ : t + 1 < Q.length := by
      simp only [List.length_take] at ht
      omega
    rw [tl_take_of_lt Q (by omega), tl_take_of_lt Q htN]
    exact hQ.1 t htQ
  · intro a b ha hb heq
    have haN : a < n := by
      simp only [List.length_take] at ha
      omega
    have hbN : b < n := by
      simp only [List.length_take] at hb
      omega
    have haQ : a < Q.length := by
      simp only [List.length_take] at ha
      omega
    have hbQ : b < Q.length := by
      simp only [List.length_take] at hb
      omega
    rw [ps_take_of_lt Q haN, ps_take_of_lt Q hbN] at heq
    exact hQ.2 a b haQ hbQ heq

private theorem branchD_length
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    (branchD P A i j L).length = L + 1 := by
  simp [branchD, List.length_take, Nat.min_eq_left h.hL]

private theorem branchD_dropLast
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    (branchD P A i j L).dropLast = (back P A i j).take L := by
  unfold branchD
  have hd := dropLast_take (back P A i j) (L + 1) h.hL
  simpa using hd

private theorem tl_branchD
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L t : ℕ} (h : P8Data S m P A s i j L)
    (ht : t < L + 1) :
    tl (branchD P A i j L) t = tl (back P A i j) t := by
  unfold branchD
  exact tl_take_of_lt (back P A i j) ht

private theorem ps_branchD
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L t : ℕ} (h : P8Data S m P A s i j L)
    (ht : t < L + 1) :
    ps (branchD P A i j L) t = ps (back P A i j) t := by
  exact congrArg Prod.fst (tl_branchD h ht)

private theorem branchD_path
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    IsPath S (branchD P A i j L) := by
  simpa [branchD] using isPath_take (back_path h).1 (L + 1)

private theorem branchD_inventory
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    ∀ a ∈ branchD P A i j L, a.2 ∈ S.tileSet := by
  intro a ha
  apply (back_path h).2 a
  apply List.mem_of_mem_take
  simpa [branchD] using ha

private theorem branch_head_tile
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    tl (branchD P A i j L) 0 = tl P (i + 1) := by
  rw [tl_branchD h (by omega), back_head_tile h]

private theorem branch_last_tile
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    tl (branchD P A i j L) ((branchD P A i j L).length - 1) =
      tl (back P A i j) L := by
  rw [branchD_length h]
  have hsub : L + 1 - 1 = L := by omega
  rw [hsub, tl_branchD h (by omega)]

private theorem branchD_eq_retained_append
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    branchD P A i j L =
      (back P A i j).take L ++ [tl (back P A i j) L] := by
  have hL := h.hL
  have hL1 := h.hL1
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  unfold branchD
  have hLt : L < (back P A i j).length := by omega
  rw [List.take_succ_eq_append_getElem hLt]
  simp [tl, hLt]

private theorem full_eq_retained_append
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    P.take (i + 1) ++ branchD P A i j L =
      (P.take (i + 1) ++ (back P A i j).take L) ++
        [tl (back P A i j) L] := by
  rw [branchD_eq_retained_append h, List.append_assoc]

private theorem ps_Pi_eq_shift_Aj
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    ps P i = ps A j + (ps P i - ps P j) := by
  have hAj := A_j_tile h
  change (tl P i).1 = (tl A j).1 + (ps P i - ps P j)
  rw [hAj]
  funext q
  simp only [ps, Pi.add_apply, Pi.sub_apply]
  omega

private theorem target_mid2_shift
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L)
    (q : Fin 2) :
    mid2 (P.take (i + 1) ++ branchD P A i j L) i q =
      mid2 A j q + 2 * (ps P i - ps P j) q := by
  have hL := h.hL
  have hL1 := h.hL1
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  have hiP : i + 1 ≤ P.length := by
    have hjP : j + 1 < P.length := h.pair.2.1
    have hij := h.pair.1
    omega
  have hleft :
      ps (P.take (i + 1) ++ branchD P A i j L) i = ps P i :=
    ps_take_append_left P (branchD P A i j L) hiP (by omega)
  have hright :
      ps (P.take (i + 1) ++ branchD P A i j L) (i + 1) =
        ps (branchD P A i j L) 0 := by
    simpa using
      (ps_take_append_right P (branchD P A i j L) hiP (t := 0))
  have hD0 : ps (branchD P A i j L) 0 = ps (back P A i j) 0 :=
    ps_branchD h (by omega)
  have hB0 := ps_back h (t := 0) (by omega)
  have hPi := ps_Pi_eq_shift_Aj h
  have e1 := congrFun hleft q
  have e2 := congrFun hright q
  have e3 := congrFun hD0 q
  have e4 := congrFun hB0 q
  have e5 := congrFun hPi q
  unfold mid2
  simp only [Pi.add_apply, Pi.sub_apply, Nat.add_zero] at e1 e2 e3 e4 e5 ⊢
  omega

private theorem omitted_mid2_shift
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L)
    (q : Fin 2) :
    mid2 (P.take (i + 1) ++ branchD P A i j L) (i + L) q =
      mid2 A (j + L) q + 2 * (ps P i - ps P j) q := by
  have hL := h.hL
  have hL1 := h.hL1
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  have hiP : i + 1 ≤ P.length := by
    have hjP : j + 1 < P.length := h.pair.2.1
    have hij := h.pair.1
    omega
  have hleft :
      ps (P.take (i + 1) ++ branchD P A i j L) (i + L) =
        ps (branchD P A i j L) (L - 1) := by
    rw [show i + L = i + 1 + (L - 1) by omega]
    exact ps_take_append_right P (branchD P A i j L) hiP
  have hright :
      ps (P.take (i + 1) ++ branchD P A i j L) (i + L + 1) =
        ps (branchD P A i j L) L := by
    rw [show i + L + 1 = i + 1 + L by omega]
    exact ps_take_append_right P (branchD P A i j L) hiP
  have hDleft :
      ps (branchD P A i j L) (L - 1) =
        ps (back P A i j) (L - 1) :=
    ps_branchD h (by omega)
  have hDright :
      ps (branchD P A i j L) L = ps (back P A i j) L :=
    ps_branchD h (by omega)
  have hBleft := ps_back h (t := L - 1) (by omega)
  have hBright := ps_back h (t := L) (by omega)
  have hBleft' :
      ps (back P A i j) (L - 1) =
        ps A (j + L) + (ps P i - ps P j) := by
    rw [hBleft, show j + 1 + (L - 1) = j + L by omega]
  have hBright' :
      ps (back P A i j) L =
        ps A (j + L + 1) + (ps P i - ps P j) := by
    rw [hBright, show j + 1 + L = j + L + 1 by omega]
  unfold mid2
  rw [hleft, hright, hDleft, hDright, hBleft', hBright']
  simp only [Pi.add_apply]
  ring

private theorem omitted_mid2_eq_branch
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    mid2 (P.take (i + 1) ++ branchD P A i j L) (i + L) =
      mid2 (branchD P A i j L)
        ((branchD P A i j L).length - 2) := by
  have hL := h.hL
  have hL1 := h.hL1
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  have hiP : i + 1 ≤ P.length := by
    have hjP : j + 1 < P.length := h.pair.2.1
    have hij := h.pair.1
    omega
  have hDlen := branchD_length h
  have hleft :
      ps (P.take (i + 1) ++ branchD P A i j L) (i + L) =
        ps (branchD P A i j L) (L - 1) := by
    rw [show i + L = i + 1 + (L - 1) by omega]
    exact ps_take_append_right P (branchD P A i j L) hiP
  have hright :
      ps (P.take (i + 1) ++ branchD P A i j L) (i + L + 1) =
        ps (branchD P A i j L) L := by
    rw [show i + L + 1 = i + 1 + L by omega]
    exact ps_take_append_right P (branchD P A i j L) hiP
  unfold mid2
  rw [hleft, hright, hDlen]
  have hsub₀ : L + 1 - 2 = L - 1 := by omega
  have hsub₁ : L + 1 - 2 + 1 = L := by omega
  rw [hsub₀, show L - 1 + 1 = L by omega]

private theorem reference_no_backstep
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    ∀ t, t + 2 < (P.take (i + 1) ++ branchD P A i j L).length →
      ps (P.take (i + 1) ++ branchD P A i j L) (t + 2) ≠
        ps (P.take (i + 1) ++ branchD P A i j L) t := by
  have hL := h.hL
  have hL1 := h.hL1
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  intro t ht heq
  let D := branchD P A i j L
  have hiP : i + 1 ≤ P.length := by
    have hjP : j + 1 < P.length := h.pair.2.1
    have hij := h.pair.1
    omega
  have hDpath : IsPath S D := by
    simpa [D] using branchD_path h
  have hDlen : D.length = L + 1 := by
    simpa [D] using branchD_length h
  have hfullLen : (P.take (i + 1) ++ D).length = i + 1 + D.length := by
    simp [Nat.min_eq_left hiP]
  change ps (P.take (i + 1) ++ D) (t + 2) =
    ps (P.take (i + 1) ++ D) t at heq
  change t + 2 < (P.take (i + 1) ++ D).length at ht
  by_cases hleft : t + 2 < i + 1
  · have ht0 : t < i + 1 := by omega
    have hp0 := ps_take_append_left P D hiP ht0
    have hp2 := ps_take_append_left P D hiP hleft
    rw [hp2, hp0] at heq
    have hidx := h.hP.1.1.2 (t + 2) t (by omega) (by omega) heq
    omega
  · by_cases hjoin0 : t + 2 = i + 1
    · have ht0 : t < i + 1 := by omega
      have hp0 := ps_take_append_left P D hiP ht0
      have hp2 : ps (P.take (i + 1) ++ D) (t + 2) = ps D 0 := by
        rw [hjoin0]
        simpa using (ps_take_append_right P D hiP (t := 0))
      have hD0 : ps D 0 = ps P (i + 1) := by
        change (tl D 0).1 = (tl P (i + 1)).1
        simpa [D] using congrArg Prod.fst (branch_head_tile h)
      rw [hp2, hp0, hD0] at heq
      have hidx := h.hP.1.1.2 (i + 1) t (by omega) (by omega) heq
      omega
    · have hgt : i + 1 < t + 2 := by omega
      by_cases htleft : t < i + 1
      · have hti : t = i := by omega
        subst t
        have hp0 := ps_take_append_left P D hiP (show i < i + 1 by omega)
        have hp2 : ps (P.take (i + 1) ++ D) (i + 2) = ps D 1 := by
          rw [show i + 2 = i + 1 + 1 by omega]
          exact ps_take_append_right P D hiP
        have hD1 : ps D 1 = ps (back P A i j) 1 := by
          simpa [D] using ps_branchD h (show 1 < L + 1 by omega)
        have hB1 := ps_back h (t := 1) (by omega)
        have hB1' : ps (back P A i j) 1 =
            ps A (j + 2) + (ps P i - ps P j) := by
          simpa using hB1
        have hPi := ps_Pi_eq_shift_Aj h
        rw [hp2, hp0, hD1, hB1'] at heq
        have hAeq : ps A (j + 2) = ps A j := by
          funext q
          have hq := congrFun heq q
          have hPq := congrFun hPi q
          simp only [Pi.add_apply, Pi.sub_apply] at hq hPq
          omega
        have hjA : j < A.length := by
          have := h.visA.1
          unfold HasGlue at this
          omega
        have hj2A : j + 2 < A.length := by
          have hb1 : 1 < (back P A i j).length := by omega
          have := back_source_bound h hb1
          omega
        have hidx := h.hA.1.1.2 (j + 2) j hj2A hjA hAeq
        omega
      · have htRight : i + 1 ≤ t := by omega
        let r := t - (i + 1)
        have htr : t = i + 1 + r := by
          dsimp [r]
          omega
        have hr2 : r + 2 < D.length := by
          rw [hfullLen, htr] at ht
          omega
        have hp0 : ps (P.take (i + 1) ++ D) t = ps D r := by
          rw [htr]
          exact ps_take_append_right P D hiP
        have hp2 : ps (P.take (i + 1) ++ D) (t + 2) = ps D (r + 2) := by
          rw [htr, show i + 1 + r + 2 = i + 1 + (r + 2) by omega]
          exact ps_take_append_right P D hiP
        rw [hp2, hp0] at heq
        have hidx := hDpath.2 (r + 2) r hr2 (by omega) heq
        omega

/-- R6 at P8a: the omitted edge does not hide glue `i`. -/
theorem full_visible
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ} (h : P8Data S m P A s i j L) :
    Visible (P.take (i + 1) ++ branchD P A i j L) i := by
  have hL := h.hL
  have hL1 := h.hL1
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  let B := back P A i j
  let E := P.take (i + 1) ++ B.take L
  let F := P.take (i + 1) ++ branchD P A i j L
  change Visible F i
  have hEvis : Visible E i := by
    simpa [E, B] using h.visI
  have hFappend : F = E ++ [tl B L] := by
    simpa [F, E, B] using full_eq_retained_append h
  have hiP : i + 1 ≤ P.length := by
    have hjP : j + 1 < P.length := h.pair.2.1
    have hij := h.pair.1
    omega
  have hElen : E.length = i + 1 + L := by
    dsimp [E, B]
    simp [Nat.min_eq_left hiP,
      Nat.min_eq_left (show L ≤ (back P A i j).length by omega)]
  have hpre : F.take E.length = E.take E.length := by
    rw [hFappend]
    simp
  refine ⟨?_, ?_, ?_⟩
  · unfold HasGlue
    rw [hFappend]
    simp
    have hi := hEvis.1
    unfold HasGlue at hi
    omega
  · have hti : tl F i = tl E i :=
      tl_eq_of_take_eq hpre (by
        have hi := hEvis.1
        unfold HasGlue at hi
        omega)
    have hti₁ : tl F (i + 1) = tl E (i + 1) :=
      tl_eq_of_take_eq hpre hEvis.1
    simpa [ps, hti, hti₁] using hEvis.2.1
  · intro k hkGlue hki hbad
    have hkF : k + 1 < F.length := hkGlue
    by_cases hkOld : k + 1 < E.length
    · have hkGlueE : HasGlue E k := hkOld
      apply hEvis.2.2 k hkGlueE hki
      rw [mid2_eq_of_take_eq hpre hkOld,
        mid2_eq_of_take_eq hpre hEvis.1] at hbad
      exact hbad
    · have hkEq : k + 1 = E.length := by
        rw [hFappend] at hkF
        simp at hkF
        omega
      have hk : k = i + L := by omega
      subst k
      have hAjL : HasGlue A (j + L) := by
        unfold HasGlue
        have hBL := h.hL
        rw [back_length] at hBL
        omega
      have hbadA :
          mid2 A (j + L) 0 = mid2 A j 0 ∧
            mid2 A (j + L) 1 ≤ mid2 A j 1 := by
        constructor
        · have hb := hbad.1
          rw [omitted_mid2_shift h 0, target_mid2_shift h 0] at hb
          omega
        · have hb := hbad.2
          rw [omitted_mid2_shift h 1, target_mid2_shift h 1] at hb
          omega
      exact (h.visA.2.2 (j + L) hAjL (by omega)) hbadA

/-- The leaf. -/
theorem leaf
    {S : System 2 Label} {m : ℕ+} {P A : List (PTile Label)}
    {s : Side} {i j L : ℕ}
    (h : P8Data S m P A s i j L)
    (hempty : ∀ (H : List (PTile Label)) (a : ℕ),
      a + 2 ≤ (branchD P A i j L).length →
      HSuccessful S m
        (P.take (i + 1) ++ (branchD P A i j L).take (a + 1) ++ H) →
      TurnsFrom S s
        (P.take (i + 1) ++ (branchD P A i j L).take (a + 1) ++ H)
        (P.take (i + 1) ++ branchD P A i j L) →
      Visible
        (P.take (i + 1) ++ (branchD P A i j L).take (a + 1) ++ H) i →
      SameVisibleGlueOnEll S m
        (P.take (i + 1) ++ (branchD P A i j L).take (a + 1) ++ H) P →
      False) :
    let D := branchD P A i j L
    EnclosingBranch S m P i D ∧
      NowhereHSuccessful m (P.take (i + 1) ++ D.dropLast) ∧
      SameVisibleGlueOnEll S m (P.take (i + 1) ++ D.dropLast) P ∧
      (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
        HSuccessful S m (P.take (i + 1) ++ D.take (a + 1) ++ Rp) →
        TurnsFrom S s (P.take (i + 1) ++ D.take (a + 1) ++ Rp)
          (P.take (i + 1) ++ D) →
        ¬ Visible (P.take (i + 1) ++ D.take (a + 1) ++ Rp) i ∨
          LowerVisibleGlueOnEll S m
            (P.take (i + 1) ++ D.take (a + 1) ++ Rp) P) ∧
      Visible (P.take (i + 1) ++ D) i := by
  have hL := h.hL
  have hL1 := h.hL1
  have hij := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  classical
  let D := branchD P A i j L
  change EnclosingBranch S m P i D ∧
    NowhereHSuccessful m (P.take (i + 1) ++ D.dropLast) ∧
    SameVisibleGlueOnEll S m (P.take (i + 1) ++ D.dropLast) P ∧
    (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
      HSuccessful S m (P.take (i + 1) ++ D.take (a + 1) ++ Rp) →
      TurnsFrom S s (P.take (i + 1) ++ D.take (a + 1) ++ Rp)
        (P.take (i + 1) ++ D) →
      ¬ Visible (P.take (i + 1) ++ D.take (a + 1) ++ Rp) i ∨
        LowerVisibleGlueOnEll S m
          (P.take (i + 1) ++ D.take (a + 1) ++ Rp) P) ∧
    Visible (P.take (i + 1) ++ D) i
  have hiP : i + 1 < P.length := by
    have hij := h.pair.1
    have hjP : j + 1 < P.length := h.pair.2.1
    have hij := h.pair.1
    omega
  have hDlen : D.length = L + 1 := by
    simpa [D] using branchD_length h
  have hDtwo : 2 ≤ D.length := by omega
  have hDne : D ≠ [] := by
    intro hnil
    rw [hnil] at hDlen
    simp at hDlen
  have hDpath : IsPath S D := by
    simpa [D] using branchD_path h
  have hDinv : ∀ a ∈ D, a.2 ∈ S.tileSet := by
    simpa [D] using branchD_inventory h
  have hret :
      P.take (i + 1) ++ D.dropLast =
        P.take (i + 1) ++ (back P A i j).take L := by
    change P.take (i + 1) ++ (branchD P A i j L).dropLast = _
    rw [branchD_dropLast h]
  have hD0tile : tl D 0 = tl P (i + 1) := by
    simpa [D] using branch_head_tile h
  have hDlast :
      tl D (D.length - 1) = tl (back P A i j) L := by
    simpa [D] using branch_last_tile h
  have hDlastPos :
      ps D (D.length - 1) = (tl (back P A i j) L).1 := by
    exact congrArg Prod.fst hDlast
  have hOmitEq :
      mid2 (P.take (i + 1) ++ D) (i + L) =
        mid2 D (D.length - 2) := by
    simpa [D] using omitted_mid2_eq_branch h
  have hbranch : EnclosingBranch S m P i D := by
    refine ⟨h.hP, ?_, hiP, hDne, hDpath, hDinv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases h.hvis with ⟨v, hv, _⟩
      refine ⟨v, hv, ?_⟩
      have hvi := h.pair.2.2.1 v hv
      omega
    · simpa [D] using reference_no_backstep h
    · rw [hret]
      exact h.grows
    · change (tl D 0).1 = (tl P (i + 1)).1
      rw [hD0tile]
    · have hint := h.hP.1.1.1 i hiP
      rw [hD0tile]
      exact hint
    · rw [hret]
      exact h.visI
    · rcases h.stop with hcontact | hline
      · rcases hcontact with hseed | ⟨a, ha, haz⟩
        · left
          left
          rw [hDlastPos]
          exact hseed
        · rcases List.mem_append.mp ha with haP | haB
          · left
            right
            refine ⟨a, haP, ?_⟩
            rw [hDlastPos]
            exact haz
          · exfalso
            have hBpath := (back_path h).1
            rcases exists_index_tl_of_mem haB with ⟨r, hr, hra⟩
            have htakeLen : ((back P A i j).take L).length = L := by
              simp [List.length_take,
                Nat.min_eq_left (show L ≤ (back P A i j).length by omega)]
            have hrL : r < L := by omega
            have hraB : tl (back P A i j) r = a := by
              calc
                tl (back P A i j) r =
                    tl ((back P A i j).take L) r :=
                  (tl_take_of_lt (back P A i j) hrL).symm
                _ = a := hra
            have heq : ps (back P A i j) r = ps (back P A i j) L := by
              change (tl (back P A i j) r).1 =
                (tl (back P A i j) L).1
              rw [hraB]
              exact haz
            have hidx := hBpath.2 r L (by omega) (by omega) heq
            omega
      · right
        refine ⟨hDtwo, ?_, ?_⟩
        · rw [← congrFun hOmitEq 0]
          exact hline.1
        · intro u hu hux
          rw [← congrFun hOmitEq 1]
          exact hline.2 u hu hux
  refine ⟨hbranch, ?_, ?_, ?_, ?_⟩
  · rw [hret]
    exact h.low
  · rw [hret]
    exact h.same
  · intro Rp a ha hHs hturn
    let H := P.take (i + 1) ++ D.take (a + 1) ++ Rp
    change ¬ Visible H i ∨ LowerVisibleGlueOnEll S m H P
    change HSuccessful S m H at hHs
    change TurnsFrom S s H (P.take (i + 1) ++ D) at hturn
    by_cases hvis : Visible H i
    · right
      by_contra hLower
      rcases h.hvis with ⟨v, hvP, _⟩
      have hvi := h.pair.2.2.1 v hvP
      have hvle : v + 1 ≤ i := by omega
      have hprefixLen : (P.take (i + 1)).length = i + 1 := by
        simp [Nat.min_eq_left (show i + 1 ≤ P.length by omega)]
      have hHlen : i + 1 ≤ H.length := by
        dsimp [H]
        simp [hprefixLen]
      have hHP : H.take (i + 1) = P.take (i + 1) := by
        calc
          H.take (i + 1) = H.take (P.take (i + 1)).length := by
            rw [hprefixLen]
          _ = P.take (i + 1) := by simp [H]
      have hsameH : SameVisibleGlueOnEll S m H P :=
        same_visible_of_prefix_no_lower hHlen hHP hvP hvle hLower
      exact hempty Rp a (by simpa [D] using ha)
        (by simpa [H, D] using hHs)
        (by simpa [H, D] using hturn)
        (by simpa [H, D] using hvis)
        (by simpa [H, D] using hsameH)
    · exact Or.inl hvis
  · simpa [D] using full_visible h

end MW17.LeafP8

end

/- Lemmas.F12LeafP9 -/

section

namespace MW17.LeafP9

open Tile Tile.ATAM MW17 MW17.Pump MW17.PumpStop MW17.Turns

variable {Label : Type*} [DecidableEq Label]

def backW (P A : List (PTile Label)) (i j : ℕ) : List (PTile Label) :=
  (A.drop (j + 1)).map (trT (ps P i - ps P j))

def di (P A : List (PTile Label)) (i j L : ℕ) : List (PTile Label) :=
  (backW P A i j).take (L + 1)

/-- The first family, for the reference Q z = pumpL P i j (n + 1). -/
def Fam4 (S : System 2 Label) (m : ℕ+) (P : List (PTile Label)) (s : Side) (i j n : ℕ)
    (H : List (PTile Label)) : Prop :=
  HSuccessful S m H ∧ ∃ r, j < r ∧ r + 1 ≤ n ∧ r + 1 < H.length ∧
    H.take (r + 1) = (pumpL P i j (n + 1)).take (r + 1) ∧
    TurnAt S s (pumpL P i j (n + 1)) r (tl H (r + 1)) ∧
    Visible H j ∧ SameVisibleGlueOnEll S m H P

/-- The forward translate of D_i[0..a] S. -/
def fwd (P : List (PTile Label)) (i j : ℕ) (X : List (PTile Label)) : List (PTile Label) :=
  X.map (trT (ps P j - ps P i))

structure P9Data (S : System 2 Label) (m : ℕ+) (P A U Sx : List (PTile Label)) (s : Side)
    (i j n L a t : ℕ) : Prop where
  hP : HSuccessful S m P
  hvis : VisibleOnEllIn S m P s
  pair : Lemma58Pair S m P s i j
  hn : j + 2 ≤ n
  memA : Fam4 S m P s i j n A
  latest : ∀ H, Fam4 S m P s i j n H → ¬ TurnsFrom S s H A
  agreeA : A.take (j + 2) = pumpL P i j (j + 2)
  hL : L + 1 ≤ (backW P A i j).length
  ha : a + 2 ≤ (di P A i j L).length
  hU : U = P.take (i + 1) ++ (di P A i j L).take (a + 1) ++ Sx
  memU : HSuccessful S m U
  turnU : TurnAt S s (P.take (i + 1) ++ di P A i j L) (i + 1 + a) (tl Sx 0)
  hSx : t + 1 ≤ Sx.length
  visU : Visible U i
  sameU : SameVisibleGlueOnEll S m U P
  grows : GrowsFrom S S.seedState (P.take (j + 1) ++ fwd P i j ((di P A i j L).take (a + 1) ++ Sx.take t))
  low : NowhereHSuccessful m (P.take (j + 1) ++ fwd P i j ((di P A i j L).take (a + 1) ++ Sx.take t))
  same : SameVisibleGlueOnEll S m
    (P.take (j + 1) ++ fwd P i j ((di P A i j L).take (a + 1) ++ Sx.take t)) P
  visJ : Visible (P.take (j + 1) ++ fwd P i j ((di P A i j L).take (a + 1) ++ Sx.take t)) j
  stop : (S.seed (trT (ps P j - ps P i) (tl Sx t)).1 ≠ none ∨
           ∃ b ∈ P.take (j + 1) ++ fwd P i j ((di P A i j L).take (a + 1) ++ Sx.take t),
             b.1 = (trT (ps P j - ps P i) (tl Sx t)).1) ∨
         (mid2 (P.take (j + 1) ++ fwd P i j ((di P A i j L).take (a + 1) ++ Sx.take (t + 1)))
             (j + a + t + 1) 0 = ell2 S m ∧
           ∀ u, HasGlue P u → mid2 P u 0 = ell2 S m →
             mid2 (P.take (j + 1) ++ fwd P i j ((di P A i j L).take (a + 1) ++ Sx.take (t + 1)))
               (j + a + t + 1) 1 < mid2 P u 1)

def branchD (P A Sx : List (PTile Label)) (i j L a t : ℕ) : List (PTile Label) :=
  fwd P i j ((di P A i j L).take (a + 1) ++ Sx.take (t + 1))

private theorem p9v_tl_take {X : List (PTile Label)} {q r : ℕ}
    (hq : q < r) : tl (X.take r) q = tl X q := by
  simp only [tl, List.getD, List.getElem?_take_of_lt hq]

private theorem p9v_tl_append_left {X Y : List (PTile Label)} {q : ℕ}
    (hq : q < X.length) : tl (X ++ Y) q = tl X q := by
  simp only [tl, List.getD, List.getElem?_append_left hq]

private theorem p9v_tl_append_right {X Y : List (PTile Label)} {q : ℕ}
    (hq : X.length ≤ q) : tl (X ++ Y) q = tl Y (q - X.length) := by
  simp only [tl, List.getD, List.getElem?_append_right hq]

private theorem p9v_tl_map {X : List (PTile Label)} {q : ℕ}
    (v : MW17.Pos) (hq : q < X.length) :
    tl (X.map (trT v)) q = trT v (tl X q) := by
  simp [tl, List.getD, hq]

private theorem p9v_tl_head {P R : List (PTile Label)} {k q : ℕ}
    (hk : k + 1 ≤ P.length) (hq : q < k + 1) :
    tl (P.take (k + 1) ++ R) q = tl P q := by
  have hl : (P.take (k + 1)).length = k + 1 := by
    simp only [List.length_take, Nat.min_eq_left hk]
  rw [p9v_tl_append_left (by omega : q < (P.take (k + 1)).length)]
  exact p9v_tl_take hq

private theorem p9v_tl_tail {P R : List (PTile Label)} {k q : ℕ}
    (hk : k + 1 ≤ P.length) :
    tl (P.take (k + 1) ++ R) (k + 1 + q) = tl R q := by
  have hl : (P.take (k + 1)).length = k + 1 := by
    simp only [List.length_take, Nat.min_eq_left hk]
  have hq : (P.take (k + 1)).length ≤ k + 1 + q := by omega
  rw [p9v_tl_append_right hq, hl]
  simp

private theorem p9v_tl_append_take {X Y : List (PTile Label)} {r q : ℕ}
    (hq : q < (X ++ Y.take r).length) :
    tl (X ++ Y.take r) q = tl (X ++ Y) q := by
  by_cases hx : q < X.length
  · rw [p9v_tl_append_left hx, p9v_tl_append_left hx]
  · have hx' : X.length ≤ q := by omega
    have hqr : q - X.length < r := by
      simp only [List.length_append, List.length_take] at hq
      omega
    rw [p9v_tl_append_right hx', p9v_tl_append_right hx']
    exact p9v_tl_take hqr

private theorem p9v_tl_forward_tail
    {P X Y : List (PTile Label)} {k q r : ℕ} (v : MW17.Pos)
    (hk : k + 1 ≤ P.length) (hq : q < (X ++ Y.take r).length) :
    tl (P.take (k + 1) ++ (X ++ Y.take r).map (trT v)) (k + 1 + q) =
      trT v (tl (X ++ Y) q) := by
  rw [p9v_tl_tail hk, p9v_tl_map v hq, p9v_tl_append_take hq]

private theorem p9g_tl_drop (X : List (PTile Label)) (r q : ℕ) :
    tl (X.drop r) q = tl X (r + q) := by
  simp only [tl, List.getD, List.getElem?_drop]

private theorem p9g_eq_of_tl {X Y : List (PTile Label)}
    (hl : X.length = Y.length)
    (ht : ∀ q, q < X.length → tl X q = tl Y q) : X = Y := by
  apply List.ext_getElem hl
  intro q hq hq'
  simpa [tl, List.getD, hq, hq'] using ht q hq

private theorem take_eq_of_take_eq
    {P Q : List (PTile Label)} {n m : ℕ}
    (h : P.take n = Q.take n) (hm : m ≤ n) :
    P.take m = Q.take m := by
  have h' := congrArg (fun X : List (PTile Label) => X.take m) h
  simpa [List.take_take, Nat.min_eq_left hm] using h'

private theorem tl_eq_of_take_eq
    {P Q : List (PTile Label)} {n k : ℕ}
    (h : P.take n = Q.take n) (hk : k < n) :
    tl P k = tl Q k := by
  have h' := congrArg (fun X : List (PTile Label) => tl X k) h
  simpa only [p9v_tl_take hk] using h'

private theorem ps_eq_of_take_eq
    {P Q : List (PTile Label)} {n k : ℕ}
    (h : P.take n = Q.take n) (hk : k < n) :
    ps P k = ps Q k :=
  congrArg Prod.fst (tl_eq_of_take_eq h hk)

private theorem p9g_tl_mem {X : List (PTile Label)} {k : ℕ}
    (hk : k < X.length) : tl X k ∈ X := by
  simpa [tl, List.getD, hk] using List.getElem_mem hk

private theorem path_take {S : System 2 Label} {X : List (PTile Label)}
    (h : IsPath S X) (r : ℕ) : IsPath S (X.take r) := by
  have hr := List.length_take_le r X
  have hx := List.length_take_le' r X
  constructor
  · intro k hk
    have hkr : k + 1 < r := by omega
    have hkx : k + 1 < X.length := by omega
    rw [p9v_tl_take (by omega : k < r), p9v_tl_take hkr]
    exact h.1 k hkx
  · intro k q hk hq he
    have hkr : k < r := by omega
    have hqr : q < r := by omega
    have hkx : k < X.length := by omega
    have hqx : q < X.length := by omega
    change (tl (X.take r) k).1 = (tl (X.take r) q).1 at he
    rw [p9v_tl_take hkr, p9v_tl_take hqr] at he
    exact h.2 k q hkx hqx he

private theorem take_succ_tile (X : List (PTile Label)) {k : ℕ}
    (hk : k < X.length) : X.take (k + 1) = X.take k ++ [tl X k] := by
  simpa [tl, List.getD, hk] using List.take_succ_eq_append_getElem hk

private theorem path_at {S : System 2 Label} {X : List (PTile Label)}
    (h : IsPath S X) {k : ℕ} (hk : k + 1 < X.length) :
    IsPath S (X.take (k + 1) ++ [tl X (k + 1)]) := by
  rw [← take_succ_tile X hk]
  exact path_take h (k + 1 + 1)

private theorem p9g_alen
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    j + 1 + (a + 2) ≤ A.length := by
  have hd : a + 2 ≤ (backW P A i j).length :=
    h.ha.trans (List.length_take_le' (L + 1) (backW P A i j))
  simp only [backW, List.length_map, List.length_drop] at hd
  omega

private theorem p9g_xlen
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    ((di P A i j L).take (a + 1)).length = a + 1 := by
  have ha0 : a + 1 ≤ (di P A i j L).length := by have := h.ha; omega
  exact List.length_take_of_le ha0

private theorem p9g_front
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t q : ℕ} (h : P9Data S m P A U Sx s i j n L a t)
    (hq : q ≤ j) : tl A q = tl P q := by
  have he : tl (A.take (j + 2)) q = tl (pumpL P i j (j + 2)) q := by
    rw [h.agreeA]
  rw [p9v_tl_take (by omega : q < j + 2),
    tl_pumpL P (by omega : q < j + 2),
    pumpW_of_le P h.pair.1 hq] at he
  exact he

private theorem p9g_Afirst
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    tl A (j + 1) = pumpW P i j (j + 1) := by
  have he : tl (A.take (j + 2)) (j + 1) = tl (pumpL P i j (j + 2)) (j + 1) := by
    rw [h.agreeA]
  rw [p9v_tl_take (by omega : j + 1 < j + 2),
    tl_pumpL P (by omega : j + 1 < j + 2)] at he
  exact he

private theorem p9g_di_fwd
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t k : ℕ} (h : P9Data S m P A U Sx s i j n L a t)
    (hk : k < a + 2) :
    trT (ps P j - ps P i) (tl (di P A i j L) k) = tl A (j + 1 + k) := by
  have hkdi : k < (di P A i j L).length := by have := h.ha; omega
  have hkL : k < L + 1 := by
    have hh := List.length_take_le (L + 1) (backW P A i j)
    change (di P A i j L).length ≤ L + 1 at hh
    omega
  have hkback : k < (backW P A i j).length := by
    have hh := List.length_take_le' (L + 1) (backW P A i j)
    change (di P A i j L).length ≤ (backW P A i j).length at hh
    omega
  have hkdrop : k < (A.drop (j + 1)).length := by
    simpa only [backW, List.length_map] using hkback
  unfold di
  rw [p9v_tl_take hkL]
  unfold backW
  rw [p9v_tl_map (ps P i - ps P j) hkdrop, p9g_tl_drop,
    trT_trT, show (ps P i - ps P j) + (ps P j - ps P i) = 0 by abel,
    trT_zero]

private theorem p9g_fwdX
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    fwd P i j ((di P A i j L).take (a + 1)) =
      (A.drop (j + 1)).take (a + 1) := by
  have hx := p9g_xlen h
  have hA := p9g_alen h
  have ha : a + 1 ≤ (A.drop (j + 1)).length := by
    simp only [List.length_drop]
    omega
  apply p9g_eq_of_tl
  · simp only [fwd, List.length_map, hx, List.length_take, Nat.min_eq_left ha]
  · intro k hk
    have hk0 : k < a + 1 := by simpa only [fwd, List.length_map, hx] using hk
    change tl (((di P A i j L).take (a + 1)).map
      (trT (ps P j - ps P i))) k = tl ((A.drop (j + 1)).take (a + 1)) k
    rw [p9v_tl_map (ps P j - ps P i) (by omega),
      p9v_tl_take hk0, p9v_tl_take hk0, p9g_tl_drop]
    exact p9g_di_fwd h (by omega)

private theorem p9g_ulen
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    U.length = i + 1 + (a + 1 + Sx.length) := by
  have hi : i + 1 ≤ P.length := by
    have hij : i < j := h.pair.1
    have hj : j + 1 < P.length := h.pair.2.1
    omega
  have hx := p9g_xlen h
  rw [h.hU]
  simp only [List.length_append, List.length_take, Nat.min_eq_left hi] at *
  omega

private theorem p9g_Dlen
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    (branchD P A Sx i j L a t).length = a + t + 2 := by
  have ha0 : a + 1 ≤ (di P A i j L).length := by have := h.ha; omega
  simp only [branchD, fwd, List.length_map, List.length_append,
    List.length_take, Nat.min_eq_left ha0, Nat.min_eq_left h.hSx]
  omega

private theorem p9g_Dsource
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t k : ℕ} (h : P9Data S m P A U Sx s i j n L a t)
    (hk : k < (branchD P A Sx i j L a t).length) :
    tl (branchD P A Sx i j L a t) k =
      trT (ps P j - ps P i) (tl U (i + 1 + k)) := by
  let X := (di P A i j L).take (a + 1)
  have hi : i + 1 ≤ P.length := by
    have hij : i < j := h.pair.1
    have hj : j + 1 < P.length := h.pair.2.1
    omega
  have hUeq : U = P.take (i + 1) ++ (X ++ Sx) := by
    simpa only [X, List.append_assoc] using h.hU
  have hUt : tl U (i + 1 + k) = tl (X ++ Sx) k := by
    rw [hUeq]
    exact p9v_tl_tail hi
  have hk' : k < (X ++ Sx.take (t + 1)).length := by
    simpa only [branchD, fwd, List.length_map, X] using hk
  change tl ((X ++ Sx.take (t + 1)).map (trT (ps P j - ps P i))) k =
    trT (ps P j - ps P i) (tl U (i + 1 + k))
  rw [p9v_tl_map (ps P j - ps P i) hk',
    p9v_tl_append_take hk', hUt]

private theorem p9g_Dconcat
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    branchD P A Sx i j L a t =
      fwd P i j ((di P A i j L).take (a + 1) ++ Sx.take t) ++
        [trT (ps P j - ps P i) (tl Sx t)] := by
  have ht : t < Sx.length := by have := h.hSx; omega
  rw [branchD, take_succ_tile Sx ht]
  simp only [fwd, List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private theorem p9g_Ddrop
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    (branchD P A Sx i j L a t).dropLast =
      fwd P i j ((di P A i j L).take (a + 1) ++ Sx.take t) := by
  rw [p9g_Dconcat h, List.dropLast_concat]

private theorem p9g_Dfirst
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    tl (branchD P A Sx i j L a t) 0 = tl A (j + 1) := by
  let X := (di P A i j L).take (a + 1)
  have hx : X.length = a + 1 := p9g_xlen h
  have hxp : 0 < X.length := by omega
  have hall : 0 < (X ++ Sx.take (t + 1)).length := by
    rw [List.length_append]
    omega
  change tl ((X ++ Sx.take (t + 1)).map (trT (ps P j - ps P i))) 0 =
    tl A (j + 1)
  rw [p9v_tl_map (ps P j - ps P i) hall, p9v_tl_append_left hxp]
  change trT (ps P j - ps P i) (tl ((di P A i j L).take (a + 1)) 0) =
    tl A (j + 1)
  rw [p9v_tl_take (by omega : 0 < a + 1)]
  simpa only [Nat.add_zero] using p9g_di_fwd h (k := 0) (by omega)

private theorem p9g_EB
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    let E := P.take (j + 1) ++ branchD P A Sx i j L a t
    let B := P.take (j + 1) ++
      fwd P i j ((di P A i j L).take (a + 1) ++ Sx)
    E.length ≤ B.length ∧ E.take E.length = B.take E.length := by
  let X := (di P A i j L).take (a + 1)
  let E := P.take (j + 1) ++ (X ++ Sx.take (t + 1)).map (trT (ps P j - ps P i))
  let B := P.take (j + 1) ++ (X ++ Sx).map (trT (ps P j - ps P i))
  change E.length ≤ B.length ∧ E.take E.length = B.take E.length
  have hj : j + 1 ≤ P.length := Nat.le_of_lt h.pair.2.1
  have hplen : (P.take (j + 1)).length = j + 1 := List.length_take_of_le hj
  have hx : X.length = a + 1 := p9g_xlen h
  have hy : (X ++ Sx.take (t + 1)).length = a + 1 + (t + 1) := by
    simp only [List.length_append, hx, List.length_take, Nat.min_eq_left h.hSx]
  have hv : (X ++ Sx).length = a + 1 + Sx.length := by
    simp only [List.length_append, hx]
  have he : E.length = j + 1 + (a + 1 + (t + 1)) := by
    simp only [E, List.length_append, List.length_map, hplen, hy]
  have hb : B.length = j + 1 + (a + 1 + Sx.length) := by
    simp only [B, List.length_append, List.length_map, hplen, hv]
  have hlen : E.length ≤ B.length := by have := h.hSx; omega
  refine ⟨hlen, ?_⟩
  rw [List.take_length]
  apply p9g_eq_of_tl
  · simp only [List.length_take, Nat.min_eq_left hlen]
  · intro k hk
    rw [p9v_tl_take hk]
    by_cases hk0 : k < j + 1
    · have he0 : tl E k = tl P k := p9v_tl_head hj hk0
      have hb0 : tl B k = tl P k := p9v_tl_head hj hk0
      exact he0.trans hb0.symm
    · have hq : k - (j + 1) < (X ++ Sx.take (t + 1)).length := by
        rw [hy]
        omega
      have hq' : k - (j + 1) < (X ++ Sx).length := by
        rw [hv]
        have := h.hSx
        omega
      change tl (P.take (j + 1) ++
        (X ++ Sx.take (t + 1)).map (trT (ps P j - ps P i))) k =
        tl (P.take (j + 1) ++ (X ++ Sx).map (trT (ps P j - ps P i))) k
      rw [show k = j + 1 + (k - (j + 1)) by omega,
        p9v_tl_forward_tail (ps P j - ps P i) hj hq,
        p9v_tl_tail hj, p9v_tl_map (ps P j - ps P i) hq']

private def AngleTurn (s : Side) (W : List (PTile Label)) (k : ℕ) (x : PTile Label) : Prop :=
  match s with
  | .plus =>
      0 < tauIndex (ps W (k - 1) - ps W k) (ps W (k + 1) - ps W k) ∧
      tauIndex (ps W (k - 1) - ps W k) (ps W (k + 1) - ps W k) <
        tauIndex (ps W (k - 1) - ps W k) (x.1 - ps W k)
  | .minus =>
      0 < tauIndex (ps W (k - 1) - ps W k) (x.1 - ps W k) ∧
      tauIndex (ps W (k - 1) - ps W k) (x.1 - ps W k) <
        tauIndex (ps W (k - 1) - ps W k) (ps W (k + 1) - ps W k)

private structure LocalDeparture (s : Side) (A B : List (PTile Label)) (β : ℕ) : Prop where
  pos : 0 < β
  lenA : β + 1 < A.length
  lenB : β + 1 < B.length
  pre : B.take (β + 1) = A.take (β + 1)
  angle : AngleTurn s A β (tl B (β + 1))

private theorem angle_of_turn {S : System 2 Label} {s : Side}
    {W : List (PTile Label)} {k : ℕ} {x : PTile Label}
    (h : TurnAt S s W k x) : AngleTurn s W k x := by
  cases s <;> exact ⟨h.2.2.2.1, h.2.2.2.2⟩

private theorem turn_of_angle {S : System 2 Label} {s : Side}
    {W : List (PTile Label)} {k : ℕ} {x : PTile Label}
    (hk : 0 < k) (hlen : k + 1 < W.length)
    (hp : IsPath S (W.take (k + 1) ++ [x]))
    (ha : AngleTurn s W k x) : TurnAt S s W k x := by
  cases s <;> exact ⟨hk, hlen, hp, ha.1, ha.2⟩

private theorem local_departure
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    LocalDeparture s A
      (P.take (j + 1) ++ fwd P i j ((di P A i j L).take (a + 1) ++ Sx))
      (j + 1 + a) := by
  let v := ps P j - ps P i
  let R := P.take (i + 1) ++ di P A i j L
  let B := P.take (j + 1) ++ fwd P i j ((di P A i j L).take (a + 1) ++ Sx)
  let C := P.take (j + 1) ++ fwd P i j ((di P A i j L).take (a + 1))
  let β := j + 1 + a
  let k := i + 1 + a
  change LocalDeparture s A B β
  have hij : i < j := h.pair.1
  have hjP : j + 1 < P.length := h.pair.2.1
  have hiP : i + 1 ≤ P.length := by omega
  have hPjlen : (P.take (j + 1)).length = j + 1 := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have hDi : a + 2 ≤ (di P A i j L).length := h.ha
  have hSx : 0 < Sx.length := by have := h.hSx; omega
  have hAlen := p9g_alen h
  have hB : B = C ++ fwd P i j Sx := by
    simp only [B, C, fwd, List.map_append, List.append_assoc]
  have hClen : C.length = β + 1 := by
    simp only [C, fwd, List.length_append, List.length_map]
    rw [hPjlen, List.length_take, Nat.min_eq_left (by omega)]
    dsimp [β]
    omega
  have hBlen : B.length = β + 1 + Sx.length := by
    rw [hB, List.length_append, hClen]
    simp only [fwd, List.length_map]
  have hpref : P.take (j + 1) = A.take (j + 1) := by
    apply p9g_eq_of_tl
    · simp only [List.length_take]
      omega
    · intro q hq
      have hq' : q < j + 1 := by simpa only [hPjlen] using hq
      rw [p9v_tl_take hq', p9v_tl_take hq']
      exact (p9g_front h (by omega : q ≤ j)).symm
  have hCA : C = A.take (β + 1) := by
    dsimp only [C]
    rw [p9g_fwdX h, hpref]
    have e : β + 1 = (j + 1) + (a + 1) := by dsimp [β]; omega
    rw [e]
    exact (List.take_add (l := A) (i := j + 1) (j := a + 1)).symm
  have hpre : B.take (β + 1) = A.take (β + 1) := by
    calc
      B.take (β + 1) = (C ++ fwd P i j Sx).take C.length := by rw [hB, hClen]
      _ = C := by simp
      _ = A.take (β + 1) := hCA
  have hshift : ∀ q, q < a + 2 →
      ps A (j + 1 + q) = ps R (i + 1 + q) + v := by
    intro q hq
    have hd := congrArg Prod.fst (p9g_di_fwd h (k := q) hq)
    have hr : tl R (i + 1 + q) = tl (di P A i j L) q :=
      p9v_tl_tail hiP
    change (tl (di P A i j L) q).1 + v = ps A (j + 1 + q) at hd
    change ps A (j + 1 + q) = (tl R (i + 1 + q)).1 + v
    rw [hr]
    exact hd.symm
  have hcur : ps A β = ps R k + v := by
    exact hshift a (by omega)
  have hnext : ps A (β + 1) = ps R (k + 1) + v := by
    simpa only [β, k, Nat.add_assoc] using hshift (a + 1) (by omega)
  have hprev : ps A (β - 1) = ps R (k - 1) + v := by
    by_cases ha0 : a = 0
    · have eβ : β - 1 = j := by dsimp [β]; omega
      have ek : k - 1 = i := by dsimp [k]; omega
      have hAj : ps A j = ps P j :=
        congrArg Prod.fst (p9g_front h (q := j) le_rfl)
      have hRi : ps R i = ps P i := by
        exact congrArg Prod.fst (p9v_tl_head hiP (by omega : i < i + 1))
      rw [eβ, ek, hAj, hRi]
      dsimp [v]
      abel
    · have eβ : β - 1 = j + 1 + (a - 1) := by dsimp [β]; omega
      have ek : k - 1 = i + 1 + (a - 1) := by dsimp [k]; omega
      rw [eβ, ek]
      exact hshift (a - 1) (by omega)
  have hBx : tl B (β + 1) = trT v (tl Sx 0) := by
    rw [hB, p9v_tl_append_right (by omega : C.length ≤ β + 1),
      show β + 1 - C.length = 0 by omega]
    change tl (Sx.map (trT v)) 0 = trT v (tl Sx 0)
    exact p9v_tl_map v hSx
  have hx : (tl B (β + 1)).1 = (tl Sx 0).1 + v := by
    rw [hBx]
    rfl
  have hin : ps A (β - 1) - ps A β = ps R (k - 1) - ps R k := by
    rw [hprev, hcur]
    abel
  have hnxt : ps A (β + 1) - ps A β = ps R (k + 1) - ps R k := by
    rw [hnext, hcur]
    abel
  have hact : (tl B (β + 1)).1 - ps A β = (tl Sx 0).1 - ps R k := by
    rw [hx, hcur]
    abel
  have htR : TurnAt S s R k (tl Sx 0) := h.turnU
  have hang : AngleTurn s A β (tl B (β + 1)) := by
    have ht := angle_of_turn htR
    cases s <;> simpa only [AngleTurn, hin, hnxt, hact] using ht
  refine ⟨?_, ?_, ?_, hpre, hang⟩
  · dsimp [β]
    omega
  · dsimp [β]
    omega
  · omega

private theorem compose_angle {S : System 2 Label} {s : Side}
    {W1 W2 W3 : List (PTile Label)} {a b : ℕ}
    (d : LocalDeparture s W1 W2 b)
    (hpath3 : IsPath S W3)
    (ha : a + 1 < W3.length)
    (h23 : W3.take (a + 1) = W2.take (a + 1))
    (t23 : TurnAt S s W2 a (tl W3 (a + 1))) :
    min a b + 1 < W1.length ∧ min a b + 1 < W3.length ∧
      W3.take (min a b + 1) = W1.take (min a b + 1) ∧
      TurnAt S s W1 (min a b) (tl W3 (min a b + 1)) := by
  rcases lt_trichotomy a b with hab | hab | hba
  · rw [Nat.min_eq_left (by omega : a ≤ b)]
    have hlen : a + 1 < W1.length := by have := d.lenA; omega
    have hp : W3.take (a + 1) = W1.take (a + 1) :=
      h23.trans (take_eq_of_take_eq d.pre (by omega))
    have hprev : ps W2 (a - 1) = ps W1 (a - 1) :=
      ps_eq_of_take_eq d.pre (by omega)
    have hcur : ps W2 a = ps W1 a :=
      ps_eq_of_take_eq d.pre (by omega)
    have hnext : ps W2 (a + 1) = ps W1 (a + 1) :=
      ps_eq_of_take_eq d.pre (by omega)
    have hpos : 0 < a := by cases s <;> exact t23.1
    have hp' : IsPath S (W1.take (a + 1) ++ [tl W3 (a + 1)]) := by
      simpa only [hp] using path_at hpath3 ha
    have hang : AngleTurn s W1 a (tl W3 (a + 1)) := by
      have ht := angle_of_turn t23
      cases s <;> simpa only [AngleTurn, hprev, hcur, hnext] using ht
    exact ⟨hlen, ha, hp, turn_of_angle hpos hlen hp' hang⟩
  · subst a
    rw [Nat.min_self]
    have hp : W3.take (b + 1) = W1.take (b + 1) := h23.trans d.pre
    have hprev : ps W2 (b - 1) = ps W1 (b - 1) :=
      ps_eq_of_take_eq d.pre (by omega)
    have hcur : ps W2 b = ps W1 b :=
      ps_eq_of_take_eq d.pre (by omega)
    have hp' : IsPath S (W1.take (b + 1) ++ [tl W3 (b + 1)]) := by
      simpa only [hp] using path_at hpath3 ha
    have hang : AngleTurn s W1 b (tl W3 (b + 1)) := by
      have h12 := d.angle
      have h23' := angle_of_turn t23
      cases s with
      | plus =>
          dsimp only [AngleTurn] at h12 h23' ⊢
          rw [hprev, hcur] at h23'
          exact ⟨h12.1, lt_trans h12.2 h23'.2⟩
      | minus =>
          dsimp only [AngleTurn] at h12 h23' ⊢
          rw [hprev, hcur] at h23'
          exact ⟨h23'.1, lt_trans h23'.2 h12.2⟩
    exact ⟨d.lenA, ha, hp, turn_of_angle d.pos d.lenA hp' hang⟩
  · rw [Nat.min_eq_right (by omega : b ≤ a)]
    have hb : b + 1 < W3.length := by omega
    have hp : W3.take (b + 1) = W1.take (b + 1) :=
      (take_eq_of_take_eq h23 (by omega)).trans d.pre
    have hs : tl W3 (b + 1) = tl W2 (b + 1) :=
      tl_eq_of_take_eq h23 (by omega)
    have hp' : IsPath S (W1.take (b + 1) ++ [tl W3 (b + 1)]) := by
      simpa only [hp] using path_at hpath3 hb
    have hang : AngleTurn s W1 b (tl W3 (b + 1)) := by
      simpa only [hs] using d.angle
    exact ⟨d.lenA, hb, hp, turn_of_angle d.pos d.lenA hp' hang⟩

private theorem same_of_not_lower
    {S : System 2 Label} {m : ℕ+} {P W : List (PTile Label)} {v : ℕ}
    (hv : VisibleGlueOn P (ell2 S m) v)
    (hvW : HasGlue W v) (hm : mid2 W v = mid2 P v)
    (hn : ¬ LowerVisibleGlueOnEll S m W P) :
    SameVisibleGlueOnEll S m W P := by
  classical
  refine ⟨v, hv, hvW, ?_, ?_⟩
  · rw [hm]
    exact hv.2.1
  · intro q hq hqv hqell hqlo
    let F : Finset ℕ := (Finset.range W.length).filter
      (fun u => HasGlue W u ∧ mid2 W u 0 = ell2 S m)
    have memF : ∀ u, HasGlue W u → mid2 W u 0 = ell2 S m → u ∈ F := by
      intro u hu he
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_, hu, he⟩
      change u + 1 < W.length at hu
      omega
    have hF : F.Nonempty := ⟨q, memF q hq hqell⟩
    obtain ⟨r, hr, hmin⟩ :=
      Finset.exists_min_image F (fun u => mid2 W u 1) hF
    have hr' : HasGlue W r ∧ mid2 W r 0 = ell2 S m :=
      (Finset.mem_filter.mp hr).2
    have hrvis : VisibleGlueOn W (ell2 S m) r := by
      refine ⟨hr'.1, hr'.2, ?_⟩
      intro u hu _ he hlo
      exact (not_lt_of_ge (hmin u (memF u hu he))) hlo
    have hrq : mid2 W r 1 ≤ mid2 W q 1 := hmin q (memF q hq hqell)
    have hrv : mid2 W r 1 < mid2 P v 1 := by
      have hm1 := congrFun hm 1
      omega
    apply hn
    refine ⟨r, hrvis, ?_⟩
    intro u hu
    by_cases huv : u = v
    · simpa only [huv] using hrv
    · have hnot := hv.2.2 u hu.1 huv hu.2.1
      omega

private theorem turn_clause_of_local
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t)
    {D B : List (PTile Label)}
    (dep : LocalDeparture s A B (j + 1 + a))
    (hEB : (P.take (j + 1) ++ D).take (P.take (j + 1) ++ D).length =
      B.take (P.take (j + 1) ++ D).length)
    (hEBlen : (P.take (j + 1) ++ D).length ≤ B.length) :
    ∀ (Rp : List (PTile Label)) (b : ℕ), b + 2 ≤ D.length →
      HSuccessful S m (P.take (j + 1) ++ D.take (b + 1) ++ Rp) →
      TurnsFrom S s (P.take (j + 1) ++ D.take (b + 1) ++ Rp)
        (P.take (j + 1) ++ D) →
      ¬ Visible (P.take (j + 1) ++ D.take (b + 1) ++ Rp) j ∨
        LowerVisibleGlueOnEll S m (P.take (j + 1) ++ D.take (b + 1) ++ Rp) P := by
  classical
  intro Rp b hb hW hturns
  let E := P.take (j + 1) ++ D
  let C := P.take (j + 1) ++ D.take (b + 1)
  let W := C ++ Rp
  change HSuccessful S m W at hW
  change TurnsFrom S s W E at hturns
  change ¬ Visible W j ∨ LowerVisibleGlueOnEll S m W P
  change E.take E.length = B.take E.length at hEB
  change E.length ≤ B.length at hEBlen
  have hjP : j + 1 < P.length := h.pair.2.1
  have hPlen : (P.take (j + 1)).length = j + 1 := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have hDlen : (D.take (b + 1)).length = b + 1 := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have hClen : C.length = j + 1 + b + 1 := by
    simp only [C, List.length_append, hPlen, hDlen]
    omega
  have hE : E = C ++ D.drop (b + 1) := by
    simp only [E, C, List.append_assoc, List.take_append_drop]
  have hWC : W.take C.length = C := by simp [W]
  have hEC : E.take C.length = C := by rw [hE]; simp
  have hCW : C.length ≤ W.length := by simp [W]
  have hCE : C.length ≤ E.length := by rw [hE]; simp
  have hWE : W.take (j + 1 + b + 1) = E.take (j + 1 + b + 1) := by
    rw [← hClen, hWC, hEC]
  have hWP : W.take (j + 1) = P.take (j + 1) := by
    simpa only [W, C, List.append_assoc, hPlen] using
      (show ((P.take (j + 1)) ++ (D.take (b + 1) ++ Rp)).take
          (P.take (j + 1)).length = P.take (j + 1) by simp)
  by_cases hV : Visible W j
  · right
    by_contra hnot
    obtain ⟨v, hv, _⟩ := h.hvis
    have hvi : v < i := h.pair.2.2.1 v hv
    have hij : i < j := h.pair.1
    have hvW : HasGlue W v := by
      change v + 1 < W.length
      omega
    have hm : mid2 W v = mid2 P v := by
      unfold mid2
      rw [ps_eq_of_take_eq hWP (by omega : v < j + 1),
        ps_eq_of_take_eq hWP (by omega : v + 1 < j + 1)]
    have hsame : SameVisibleGlueOnEll S m W P :=
      same_of_not_lower hv hvW hm hnot
    rcases hturns with ⟨α, hαW, hαpre, hαturn⟩
    have htE : TurnAt S s E α (tl W (α + 1)) := by
      cases s <;> simpa [TurnAt] using hαturn
    have hαE : α + 1 < E.length := by cases s <;> exact htE.2.1
    have hαpos : 0 < α := by cases s <;> exact htE.1
    have hαge : j + 1 + b ≤ α :=
      turn_index_ge hWE (by omega) (by omega) hαW htE
    have hαB : α + 1 < B.length := by omega
    have hpreEB : E.take (α + 1) = B.take (α + 1) :=
      take_eq_of_take_eq hEB (by omega)
    have hpreWB : W.take (α + 1) = B.take (α + 1) := hαpre.trans hpreEB
    have hprev : ps E (α - 1) = ps B (α - 1) :=
      ps_eq_of_take_eq hEB (by omega)
    have hcur : ps E α = ps B α := ps_eq_of_take_eq hEB (by omega)
    have hnext : ps E (α + 1) = ps B (α + 1) :=
      ps_eq_of_take_eq hEB (by omega)
    have htB : TurnAt S s B α (tl W (α + 1)) := by
      have hp : IsPath S (B.take (α + 1) ++ [tl W (α + 1)]) := by
        simpa only [hpreWB] using path_at hW.1.1 hαW
      have hang : AngleTurn s B α (tl W (α + 1)) := by
        have ht := angle_of_turn htE
        cases s <;> simpa only [AngleTurn, hprev, hcur, hnext] using ht
      exact turn_of_angle hαpos hαB hp hang
    obtain ⟨hμA, hμW, hμpre, hμturn⟩ :=
      compose_angle dep hW.1.1 hαW hpreWB htB
    have hjμ : j < min α (j + 1 + a) := lt_min (by omega) (by omega)
    have hWA : TurnsFrom S s W A := by
      refine ⟨min α (j + 1 + a), hμW, hμpre, ?_⟩
      cases s <;> simpa [TurnAt] using hμturn
    rcases h.memA.2 with ⟨ρ, hjρ, hρn, hρA, hρpre, hρturn, _, _⟩
    obtain ⟨_, hηW, hηpre, hηturn⟩ :=
      compose (S := S) (s := s)
        (W1 := pumpL P i j (n + 1)) (W2 := A) (W3 := W)
        (a := min α (j + 1 + a)) (b := ρ)
        hρA hρpre hρturn hμW hμpre hμturn
    have hjη : j < min (min α (j + 1 + a)) ρ := lt_min hjμ hjρ
    have hηρ : min (min α (j + 1 + a)) ρ ≤ ρ := Nat.min_le_right _ _
    have hFam : Fam4 S m P s i j n W := by
      refine ⟨hW, min (min α (j + 1 + a)) ρ,
        hjη, ?_, hηW, hηpre, hηturn, hV, hsame⟩
      omega
    exact h.latest W hFam hWA
  · exact Or.inl hV

/-- R6 at P9: the omitted edge does not hide glue j. -/
theorem full_visible {S : System 2 Label} {m : ℕ+}
    {P A U Sx : List (PTile Label)} {s : Side} {i j n L a t : ℕ}
    (h : P9Data S m P A U Sx s i j n L a t) :
    Visible (P.take (j + 1) ++ branchD P A Sx i j L a t) j := by
  let d : MW17.Pos := ps P j - ps P i
  let X := (di P A i j L).take (a + 1)
  let V := X ++ Sx
  let Y := X ++ Sx.take t
  let Y' := X ++ Sx.take (t + 1)
  let C := P.take (j + 1) ++ Y.map (trT d)
  let E := P.take (j + 1) ++ Y'.map (trT d)
  have hj0 : j + 1 < P.length := h.pair.2.1
  have hij : i < j := h.pair.1
  have hjP : j + 1 ≤ P.length := by omega
  have hiP : i + 1 ≤ P.length := by omega
  have hjlen : (P.take (j + 1)).length = j + 1 := by
    simp only [List.length_take, Nat.min_eq_left hjP]
  have hilen : (P.take (i + 1)).length = i + 1 := by
    simp only [List.length_take, Nat.min_eq_left hiP]
  have hX : X.length = a + 1 := by
    have ha0 : a + 1 ≤ (di P A i j L).length := by
      have ha := h.ha
      omega
    simp only [X, List.length_take, Nat.min_eq_left ha0]
  have ht : t ≤ Sx.length := by have ht' := h.hSx; omega
  have hY : Y.length = a + 1 + t := by
    simp only [Y, List.length_append, List.length_take, hX, Nat.min_eq_left ht]
  have hY' : Y'.length = a + 1 + (t + 1) := by
    simp only [Y', List.length_append, List.length_take, hX,
      Nat.min_eq_left h.hSx]
  have hV : V.length = a + 1 + Sx.length := by
    simp only [V, List.length_append, hX]
  have hC : C.length = j + 1 + (a + 1 + t) := by
    simp only [C, List.length_append, List.length_map, hjlen, hY]
  have hE : E.length = j + 1 + (a + 1 + (t + 1)) := by
    simp only [E, List.length_append, List.length_map, hjlen, hY']
  have hUeq : U = P.take (i + 1) ++ V := by
    simpa only [V, X, List.append_assoc] using h.hU
  have hUlen : U.length = i + 1 + (a + 1 + Sx.length) := by
    rw [hUeq, List.length_append, hilen, hV]
  have hUt (q : ℕ) : tl U (i + 1 + q) = tl V q := by
    rw [hUeq]
    exact p9v_tl_tail hiP
  have hEt (q : ℕ) (hq : q < Y'.length) :
      tl E (j + 1 + q) = trT d (tl V q) := by
    exact p9v_tl_forward_tail d hjP hq
  have hCt (q : ℕ) (hq : q < Y.length) :
      tl C (j + 1 + q) = trT d (tl V q) := by
    exact p9v_tl_forward_tail d hjP hq
  have hsame (q : ℕ) (hq : q < C.length) : tl E q = tl C q := by
    by_cases hqj : q < j + 1
    · have he : tl E q = tl P q := p9v_tl_head hjP hqj
      have hc : tl C q = tl P q := p9v_tl_head hjP hqj
      exact he.trans hc.symm
    · have hr : q - (j + 1) < Y.length := by rw [hY]; rw [hC] at hq; omega
      have hr' : q - (j + 1) < Y'.length := by rw [hY']; rw [hY] at hr; omega
      rw [show q = j + 1 + (q - (j + 1)) by omega, hEt _ hr', hCt _ hr]
  have hmid (q : ℕ) (hq : q + 1 < C.length) : mid2 E q = mid2 C q := by
    change (tl E q).1 + (tl E (q + 1)).1 = (tl C q).1 + (tl C (q + 1)).1
    rw [hsame q (by omega), hsame (q + 1) hq]
  have hEp (q : ℕ) (hq : q < Y'.length) :
      ps E (j + 1 + q) = ps U (i + 1 + q) + d := by
    change (tl E (j + 1 + q)).1 = (tl U (i + 1 + q)).1 + d
    rw [hEt q hq, hUt q]
    rfl
  have hEj : ps E j = ps P j := by
    exact congrArg Prod.fst (p9v_tl_head hjP (by omega : j < j + 1))
  have hUi : ps U i = ps P i := by
    rw [hUeq]
    exact congrArg Prod.fst (p9v_tl_head hiP (by omega : i < i + 1))
  have hEj1 : ps E (j + 1) = ps U (i + 1) + d := by
    simpa only [Nat.add_zero] using hEp 0 (by rw [hY']; omega)
  have hmidJ : mid2 E j = mid2 U i + (d + d) := by
    simp only [mid2]
    rw [hEj, hEj1, hUi]
    dsimp [d]
    abel
  have hmidLast : mid2 E (j + 1 + (a + t)) =
      mid2 U (i + 1 + (a + t)) + (d + d) := by
    simp only [mid2]
    rw [hEp (a + t) (by rw [hY']; omega)]
    rw [show j + 1 + (a + t) + 1 = j + 1 + (a + t + 1) by omega]
    rw [hEp (a + t + 1) (by rw [hY']; omega)]
    rw [show i + 1 + (a + t + 1) = i + 1 + (a + t) + 1 by omega]
    abel
  have hCvis : Visible C j := by
    simpa only [C, Y, X, d, fwd] using h.visJ
  change Visible E j
  refine ⟨?_, ?_, ?_⟩
  · change j + 1 < E.length
    rw [hE]
    omega
  · change (tl E (j + 1)).1 1 = (tl E j).1 1
    rw [hsame (j + 1) (by rw [hC]; omega), hsame j (by rw [hC]; omega)]
    exact hCvis.2.1
  · intro q hq hqj hbad
    by_cases hqc : q + 1 < C.length
    · apply hCvis.2.2 q hqc hqj
      rw [hmid q hqc, hmid j hCvis.1] at hbad
      exact hbad
    · have hlast : q = j + 1 + (a + t) := by
        change q + 1 < E.length at hq
        rw [hE] at hq
        rw [hC] at hqc
        omega
      subst q
      have hu : HasGlue U (i + 1 + (a + t)) := by
        change i + 1 + (a + t) + 1 < U.length
        rw [hUlen]
        have ht' := h.hSx
        omega
      apply h.visU.2.2 (i + 1 + (a + t)) hu (by omega)
      rw [hmidLast, hmidJ] at hbad
      simp only [Pi.add_apply] at hbad
      exact ⟨by omega, by omega⟩

private theorem p9g_mem_tl {X : List (PTile Label)} {x : PTile Label}
    (hx : x ∈ X) : ∃ q, q < X.length ∧ tl X q = x := by
  obtain ⟨q, hq, he⟩ := List.getElem_of_mem hx
  exact ⟨q, hq, by simpa [tl, List.getD, hq] using he⟩

private theorem p9g_Dlast
    {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    tl (branchD P A Sx i j L a t)
        ((branchD P A Sx i j L a t).length - 1) =
      trT (ps P j - ps P i) (tl Sx t) := by
  let C := fwd P i j ((di P A i j L).take (a + 1) ++ Sx.take t)
  let z := trT (ps P j - ps P i) (tl Sx t)
  have hd : branchD P A Sx i j L a t = C ++ [z] := p9g_Dconcat h
  have he : tl (C ++ [z]) C.length = z := by
    rw [p9v_tl_append_right (by omega : C.length ≤ C.length)]
    simp [tl]
  simpa only [hd, List.length_append, List.length_singleton, Nat.add_sub_cancel] using he

private theorem p9_enclosing_from_structure
    {S : System 2 Label} {m : ℕ+} {P A U Sx D : List (PTile Label)}
    {s : Side} {i j n L a t : ℕ}
    (h : P9Data S m P A U Sx s i j n L a t)
    (hDdef : D = branchD P A Sx i j L a t)
    (hlenD : D.length = a + t + 2)
    (hsource : ∀ q, q < D.length →
      tl D q = trT (ps P j - ps P i) (tl U (i + 1 + q)))
    (hbound : ∀ q, q < D.length → i + 1 + q < U.length)
    (hdrop : D.dropLast = fwd P i j
      ((di P A i j L).take (a + 1) ++ Sx.take t))
    (hzero : tl D 0 = tl A (j + 1))
    (hAj : tl A j = tl P j)
    (hAsucc : tl A (j + 1) = pumpW P i j (j + 1))
    (hlast : tl D (D.length - 1) =
      trT (ps P j - ps P i) (tl Sx t)) :
    EnclosingBranch S m P j D := by
  let d : MW17.Pos := ps P j - ps P i
  let E := P.take (j + 1) ++ D
  have hD2 : 2 ≤ D.length := by rw [hlenD]; omega
  have hj0 : j + 1 < P.length := h.pair.2.1
  have hij : i < j := h.pair.1
  have hjP : j + 1 ≤ P.length := by omega
  have hiP : i + 1 ≤ P.length := by omega
  have hElen : E.length = j + 1 + D.length := by
    simp only [E, List.length_append, List.length_take, Nat.min_eq_left hjP]
  have hDne : D ≠ [] := by
    intro he
    rw [he] at hD2
    simp at hD2
  have hDpath : IsPath S D := by
    constructor
    · intro q hq
      rw [hsource q (by omega), hsource (q + 1) hq]
      have hu : i + 1 + q + 1 < U.length := by
        have hb := hbound (q + 1) hq
        omega
      have hb := h.memU.1.1.1 (i + 1 + q) hu
      simpa only [Nat.add_assoc] using interacts_translate d hb
    · intro q r hq hr hp
      change (tl D q).1 = (tl D r).1 at hp
      rw [hsource q hq, hsource r hr] at hp
      change ps U (i + 1 + q) + d = ps U (i + 1 + r) + d at hp
      have he := h.memU.1.1.2 (i + 1 + q) (i + 1 + r)
        (hbound q hq) (hbound r hr) (add_right_cancel hp)
      omega
  have hDinv : ∀ x ∈ D, x.2 ∈ S.tileSet := by
    intro x hx
    obtain ⟨q, hq, he⟩ := p9g_mem_tl hx
    rw [← he, hsource q hq]
    have hi := h.memU.1.2.2.2.2 (tl U (i + 1 + q))
      (p9g_tl_mem (hbound q hq))
    simpa only [trT] using hi
  have hpos0 : ps D 0 = ps P (j + 1) := by
    change (tl D 0).1 = ps P (j + 1)
    rw [hzero, hAsucc]
    exact pump_succ_pos h.pair.1
      h.pair.2.2.2.2.1.2 h.pair.2.2.2.2.2.1.2
  have hAlen : j + 1 < A.length := by
    obtain ⟨r, hjr, _, hrA, _, _, _, _⟩ := h.memA.2
    omega
  have hbond : Interacts S (tl P j) (tl D 0) := by
    have hb := h.memA.1.1.1.1 j hAlen
    rw [hAj, ← hzero] at hb
    exact hb
  have hfront (q : ℕ) (hq : q < j + 1) : ps E q = ps P q := by
    exact congrArg Prod.fst (p9v_tl_head hjP hq)
  have htail (q : ℕ) (hq : q < D.length) :
      ps E (j + 1 + q) = ps U (i + 1 + q) + d := by
    change (tl (P.take (j + 1) ++ D) (j + 1 + q)).1 =
      (tl U (i + 1 + q)).1 + d
    rw [p9v_tl_tail hjP, hsource q hq]
    rfl
  have hUi : ps U i = ps P i := by
    change (tl U i).1 = (tl P i).1
    rw [h.hU, List.append_assoc]
    exact congrArg Prod.fst (p9v_tl_head hiP (by omega : i < i + 1))
  have hEzero : ps E (j + 1) = ps D 0 := by
    have ht := p9v_tl_tail (P := P) (R := D) (k := j) (q := 0) hjP
    simpa only [Nat.add_zero] using congrArg Prod.fst ht
  have hnb : ∀ q, q + 2 < E.length → ps E (q + 2) ≠ ps E q := by
    intro q hq hback
    by_cases hbefore : q + 2 ≤ j
    · rw [hfront (q + 2) (by omega), hfront q (by omega)] at hback
      have he := h.hP.1.1.2 (q + 2) q (by omega) (by omega) hback
      omega
    · by_cases hseam : q + 2 = j + 1
      · have hx : ps E (q + 2) = ps P (q + 2) := by
          rw [hseam, hEzero, hpos0]
        rw [hx, hfront q (by omega)] at hback
        have he := h.hP.1.1.2 (q + 2) q (by omega) (by omega) hback
        omega
      · have hqj : j ≤ q := by omega
        by_cases heq : q = j
        · subst q
          have hE2 : ps E (j + 2) = ps U (i + 2) + d := by
            simpa only [Nat.add_assoc] using htail 1 (by omega)
          have hEj : ps E j = ps U i + d := by
            rw [hfront j (by omega), hUi]
            dsimp [d]
            abel
          rw [hE2, hEj] at hback
          have hi2 : i + 2 < U.length := by
            have hb := hbound 1 (by omega)
            omega
          have he := h.memU.1.1.2 (i + 2) i hi2 (by omega)
            (add_right_cancel hback)
          omega
        · let r := q - (j + 1)
          have hqr : j + 1 + r = q := by dsimp [r]; omega
          have hr2 : r + 2 < D.length := by
            rw [hElen] at hq
            dsimp [r]
            omega
          have hE0 : ps E q = ps U (i + 1 + r) + d := by
            rw [← hqr]
            exact htail r (by omega)
          have hE2 : ps E (q + 2) = ps U (i + 1 + (r + 2)) + d := by
            rw [show q + 2 = j + 1 + (r + 2) by omega]
            exact htail (r + 2) hr2
          rw [hE2, hE0] at hback
          have he := h.memU.1.1.2 (i + 1 + (r + 2)) (i + 1 + r)
            (hbound (r + 2) hr2) (hbound r (by omega)) (add_right_cancel hback)
          omega
  have hgrows : GrowsFrom S S.seedState (P.take (j + 1) ++ D.dropLast) := by
    rw [hdrop]
    exact h.grows
  have hvis : Visible (P.take (j + 1) ++ D.dropLast) j := by
    rw [hdrop]
    exact h.visJ
  have hmidEnd : mid2 E (j + a + t + 1) = mid2 D (D.length - 2) := by
    change (tl E (j + a + t + 1)).1 + (tl E (j + a + t + 1 + 1)).1 =
      (tl D (D.length - 2)).1 + (tl D (D.length - 2 + 1)).1
    rw [show j + a + t + 1 = j + 1 + (D.length - 2) by omega]
    rw [show j + 1 + (D.length - 2) + 1 = j + 1 + (D.length - 2 + 1) by omega]
    rw [p9v_tl_tail hjP, p9v_tl_tail hjP]
  have hfull : (P.take (j + 1) ++ fwd P i j
      ((di P A i j L).take (a + 1) ++ Sx.take (t + 1))) = E := by
    dsimp [E]
    rw [hDdef]
    rfl
  refine ⟨h.hP, ?_, h.pair.2.1, hDne, hDpath, hDinv, hnb,
    hgrows, hpos0, hbond, hvis, ?_⟩
  · obtain ⟨v, hv, _⟩ := h.hvis
    have hvi := h.pair.2.2.1 v hv
    exact ⟨v, hv, by omega⟩
  · rcases h.stop with hcollision | hcross
    · left
      rcases hcollision with hseed | ⟨x, hx, hxp⟩
      · left
        change S.seed (tl D (D.length - 1)).1 ≠ none
        rw [hlast]
        exact hseed
      · have hx' : x ∈ P.take (j + 1) ++ D.dropLast := by
          rw [hdrop]
          exact hx
        rcases List.mem_append.mp hx' with hxP | hxD
        · right
          refine ⟨x, hxP, ?_⟩
          change x.1 = (tl D (D.length - 1)).1
          rw [hlast]
          exact hxp
        · exfalso
          obtain ⟨q, hq, he⟩ := p9g_mem_tl hxD
          have hdl : D.dropLast.length = D.length - 1 := by
            rw [List.dropLast_eq_take, List.length_take]
            omega
          rw [hdl] at hq
          have hqt : tl D.dropLast q = tl D q := by
            rw [List.dropLast_eq_take]
            exact p9v_tl_take hq
          have hqx : tl D q = x := hqt.symm.trans he
          have hpos : ps D q = ps D (D.length - 1) := by
            change (tl D q).1 = (tl D (D.length - 1)).1
            rw [hqx, hlast]
            exact hxp
          have heq := hDpath.2 q (D.length - 1) (by omega) (by omega) hpos
          omega
    · right
      rw [hfull] at hcross
      refine ⟨hD2, ?_, ?_⟩
      · exact (congrFun hmidEnd 0).symm.trans hcross.1
      · intro q hq hqell
        rw [← congrFun hmidEnd 1]
        exact hcross.2 q hq hqell

/-- The leaf. -/
theorem leaf {S : System 2 Label} {m : ℕ+} {P A U Sx : List (PTile Label)} {s : Side}
    {i j n L a t : ℕ} (h : P9Data S m P A U Sx s i j n L a t) :
    let D := branchD P A Sx i j L a t
    EnclosingBranch S m P j D ∧
      NowhereHSuccessful m (P.take (j + 1) ++ D.dropLast) ∧
      SameVisibleGlueOnEll S m (P.take (j + 1) ++ D.dropLast) P ∧
      (∀ (Rp : List (PTile Label)) (b : ℕ), b + 2 ≤ D.length →
        HSuccessful S m (P.take (j + 1) ++ D.take (b + 1) ++ Rp) →
        TurnsFrom S s (P.take (j + 1) ++ D.take (b + 1) ++ Rp) (P.take (j + 1) ++ D) →
        ¬ Visible (P.take (j + 1) ++ D.take (b + 1) ++ Rp) j ∨
          LowerVisibleGlueOnEll S m (P.take (j + 1) ++ D.take (b + 1) ++ Rp) P) ∧
      Visible (P.take (j + 1) ++ D) j := by
  let D := branchD P A Sx i j L a t
  change EnclosingBranch S m P j D ∧
    NowhereHSuccessful m (P.take (j + 1) ++ D.dropLast) ∧
    SameVisibleGlueOnEll S m (P.take (j + 1) ++ D.dropLast) P ∧
    (∀ (Rp : List (PTile Label)) (b : ℕ), b + 2 ≤ D.length →
      HSuccessful S m (P.take (j + 1) ++ D.take (b + 1) ++ Rp) →
      TurnsFrom S s (P.take (j + 1) ++ D.take (b + 1) ++ Rp) (P.take (j + 1) ++ D) →
      ¬ Visible (P.take (j + 1) ++ D.take (b + 1) ++ Rp) j ∨
        LowerVisibleGlueOnEll S m (P.take (j + 1) ++ D.take (b + 1) ++ Rp) P) ∧
    Visible (P.take (j + 1) ++ D) j
  have hlen : D.length = a + t + 2 := p9g_Dlen h
  have hd : D.dropLast = fwd P i j
      ((di P A i j L).take (a + 1) ++ Sx.take t) := p9g_Ddrop h
  have hbound : ∀ q, q < D.length → i + 1 + q < U.length := by
    intro q hq
    have hu := p9g_ulen h
    have hs := h.hSx
    omega
  have henc : EnclosingBranch S m P j D :=
    p9_enclosing_from_structure h rfl hlen
      (fun q hq => p9g_Dsource h hq) hbound hd
      (p9g_Dfirst h) (p9g_front h le_rfl) (p9g_Afirst h) (p9g_Dlast h)
  obtain ⟨hEBlen, hEB⟩ := p9g_EB h
  refine ⟨henc, ?_, ?_, ?_, full_visible h⟩
  · rw [hd]
    exact h.low
  · rw [hd]
    exact h.same
  · exact turn_clause_of_local h (local_departure h) hEB hEBlen

end MW17.LeafP9

end

/- Lemmas.F11Vis -/

section

namespace MW17.VIS

open Tile Tile.ATAM Tile.Geometry Tile.Geometry.Planar MW17 MW17.Pump

variable {Label : Type*} [DecidableEq Label]

/-- `ε`-order of abscissae. -/
def Side.lt : Side → ℤ → ℤ → Prop
  | .plus, a, b => a < b
  | .minus, a, b => b < a

/-- Common hypotheses: a path, two selected glues in `V^s_P`, the second beyond the first,
and a simple prefix of the pumping of `n` tiles containing `q[0..j+1]`. -/
structure PumpPrefix (S : System 2 Label) (P : List (PTile Label))
    (s : Side) (i j n : ℕ) : Prop where
  path : IsPath S P
  hij : i < j
  hj : j + 1 < P.length
  vi : VSide P s i
  vj : VSide P s j
  ord : Side.lt s (ps P i 0) (ps P j 0)
  hn : j + 2 ≤ n
  simple : ∀ u v, u < n → v < n →
    (pumpW P i j u).1 = (pumpW P i j v).1 → u = v

/-- The positional sign corresponding to a list-side. -/
private def axisSign : Side → AxisSign
  | .plus => .positive
  | .minus => .negative

/-- Forget tile labels, retaining the path cells. -/
private def listLatticePath (S : System 2 Label) (P : List (PTile Label))
    (hpath : IsPath S P) (hpos : 0 < P.length) : LatticePath 2 where
  vertices := List.ofFn (fun k : Fin P.length => ps P k)
  ne_nil := by
    apply List.ne_nil_of_length_pos
    simpa using hpos
  chain := by
    rw [List.isChain_iff_getElem]
    intro k hk
    simp only [List.length_ofFn] at hk
    have hs := hpath.1 k hk
    change PositiveRouteStep S.glue.interactionLaw (tl P k) (tl P (k + 1)) at hs
    rcases hs with ⟨e, he, _⟩
    have hback : Adjacent (ps P (k + 1)) (ps P k) := by
      refine ⟨e, ?_⟩
      simpa [ps] using he.symm
    simpa only [List.getElem_ofFn] using hback.symm
  nodup := by
    rw [List.nodup_ofFn]
    intro a b hab
    apply Fin.ext
    exact hpath.2 a.val b.val a.isLt b.isLt hab

/-- The geometric path underlying a pump-prefix package. -/
private def geom {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n : ℕ} (h : PumpPrefix S P s i j n) : LatticePath 2 :=
  listLatticePath S P h.path (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)))

@[simp] private theorem geom_length {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n : ℕ} (h : PumpPrefix S P s i j n) :
    (geom h).vertices.length = P.length := by
  simp [geom, listLatticePath]

private theorem geom_vertexAt {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n u : ℕ} (h : PumpPrefix S P s i j n) (hu : u < P.length) :
    (geom h).vertexAt u = ps P u := by
  rw [(geom h).vertexAt_eq (by simpa using hu)]
  simp [geom, listLatticePath, List.getElem_ofFn]

/-- The list pumping agrees with the original path through `j`. -/
private theorem q_prefix {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n : ℕ} (h : PumpPrefix S P s i j n) :
    ∀ v ≤ j, (pumpW P i j v).1 = (geom h).vertexAt v := by
  intro v hv
  rw [pumpW_of_le P h.hij hv]
  simpa [ps] using (geom_vertexAt h (u := v) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)))).symm

/-- The list pumping satisfies the positional recurrence, including the boundary `v = i`. -/
private theorem q_period {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n : ℕ} (h : PumpPrefix S P s i j n) :
    ∀ v, i ≤ v →
      (pumpW P i j (v + (j - i))).1 =
        Position.translate ((geom h).vertexAt j - (geom h).vertexAt i)
          (pumpW P i j v).1 := by
  intro v hv
  by_cases hvi : v = i
  · subst v
    rw [pumpW_period_i P h.hij]
    rw [geom_vertexAt h (u := j) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))), geom_vertexAt h (u := i) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)))]
    funext k
    simp [delta, Position.translate, add_comm]
  · have hiv : i < v := by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))
    rw [pumpW_period P h.hij hiv]
    rw [geom_vertexAt h (u := j) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))), geom_vertexAt h (u := i) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)))]
    funext k
    simp [trT, delta, Position.translate, add_comm]

/-- Simplicity on `0,...,n-1`, in the inclusive convention of the positional theorem. -/
private theorem q_simple {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n : ℕ} (h : PumpPrefix S P s i j n) :
    ∀ u ≤ n - 1, ∀ v ≤ n - 1,
      (pumpW P i j u).1 = (pumpW P i j v).1 → u = v := by
  intro u hu v hv huv
  exact h.simple u v (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))) huv

/-- Consecutive cells of the list pumping are adjacent. -/
private theorem q_adj {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n u : ℕ} (h : PumpPrefix S P s i j n) :
    Adjacent (pumpW P i j u).1 (pumpW P i j (u + 1)).1 := by
  exact Tile.MW17.pump_adj (geom h) h.hij (q_prefix h) (q_period h)
    (by simpa using Nat.lt_of_succ_lt h.hj) u

private theorem side_sub_pos {s : Side} {a b : ℤ} (hs : Side.lt s a b) :
    0 < (axisSign s).coefficient * (b - a) := by
  cases s
  · have hs' : a < b := hs
    simp only [axisSign, AxisSign.coefficient]
    omega
  · have hs' : b < a := hs
    simp only [axisSign, AxisSign.coefficient]
    omega

private theorem side_mul_lt {s : Side} {a b : ℤ} (hs : Side.lt s a b) :
    (axisSign s).coefficient * a < (axisSign s).coefficient * b := by
  cases s
  · have hs' : a < b := hs
    simp only [axisSign, AxisSign.coefficient]
    omega
  · have hs' : b < a := hs
    simp only [axisSign, AxisSign.coefficient]
    omega

/-- `OutputDir` is the signed horizontal-bond predicate used by the positional VIS theorem. -/
private theorem signedAt {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n t : ℕ} (h : PumpPrefix S P s i j n)
    (hdir : OutputDir P t s.dir) : Tile.MW17.SignedAt (geom h) (axisSign s) t := by
  have hlen : t + 1 < P.length := hdir.1
  unfold Tile.MW17.SignedAt
  rw [geom_vertexAt h (u := t) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))), geom_vertexAt h (u := t + 1) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)))]
  cases s with
  | plus =>
      constructor
      · have hx := congrFun hdir.2 0
        simp [axisSign, MW17.Side.dir, MW17.east, Direction.step,
          Position.translate, AxisSign.coefficient, Pi.single_apply] at hx ⊢
        (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))
      · have hy := congrFun hdir.2 1
        simp [axisSign, MW17.Side.dir, MW17.east, Direction.step,
          Position.translate, AxisSign.coefficient, Pi.single_apply] at hy ⊢
        (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))
  | minus =>
      constructor
      · have hx := congrFun hdir.2 0
        simp [axisSign, MW17.Side.dir, MW17.west, Direction.step,
          Position.translate, AxisSign.coefficient, Pi.single_apply] at hx ⊢
        (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))
      · have hy := congrFun hdir.2 1
        simp [axisSign, MW17.Side.dir, MW17.west, Direction.step,
          Position.translate, AxisSign.coefficient, Pi.single_apply] at hy ⊢
        (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))

/-- Coordinate sums of a horizontal unit segment. -/
private theorem horizontalAt_midpoint_sums {a b : Position 2} {c r : ℤ}
    (hh : HorizontalAt (a, b) c r) :
    a 0 + b 0 = 2 * c + 1 ∧ a 1 + b 1 = 2 * r := by
  rcases hh with ⟨ha, hb, hx | hx⟩ <;> dsimp only at ha hb hx <;> omega

/-- An adjacent segment with the same midpoint abscissa as a horizontal bond is horizontal
in the same tile column. -/
private theorem horizontalAt_of_adjacent_same_midX
    {p q a b : Position 2} {c : ℤ}
    (hpq : HorizontalAt (p, q) c (p 1)) (hab : Adjacent a b)
    (hx : a 0 + b 0 = p 0 + q 0) :
    ∃ r, HorizontalAt (a, b) c r := by
  have hs := unitStep_ofPosition_iff.mpr hab
  simp only [UnitStep, Point.ofPosition_fst, Point.ofPosition_snd] at hs
  have ht := horizontalAt_midpoint_sums hpq
  rcases hs with h | h | h | h
  · refine ⟨a 1, rfl, h.2, Or.inl ?_⟩
    constructor <;> dsimp only <;> omega
  · refine ⟨a 1, rfl, h.2, Or.inr ?_⟩
    constructor <;> dsimp only <;> omega
  · exfalso
    (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))
  · exfalso
    (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))

/-- Frozen closed-ray visibility implies geometric open-south-ray visibility. -/
private theorem visibleAt_of_visible {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n t : ℕ} (h : PumpPrefix S P s i j n)
    (hsign : Tile.MW17.SignedAt (geom h) (axisSign s) t)
    (hv : Visible P t) : Tile.MW17.VisibleAt (geom h) t := by
  have htarget := Tile.MW17.SignedAt.horizontalAt hsign
  change VisibleFrom (pathObstacles (geom h)) south
    ((geom h).vertexAt t) ((geom h).vertexAt (t + 1))
  intro seg hseg x hx hhit
  obtain ⟨u, hu, rfl⟩ := (geom h).mem_bonds_iff.mp hseg
  have hadj := (geom h).adjacent_vertexAt hu
  have hhit' : SegmentHits ((geom h).vertexAt u, (geom h).vertexAt (u + 1)) x := by
    rw [(geom h).vertexAt_eq (by omega), (geom h).vertexAt_eq hu]
    exact hhit
  obtain ⟨r, hr, hhor⟩ :=
    (southRay_hits_iff htarget hadj).mp ⟨x, hx, hhit'⟩
  have huP : u + 1 < P.length := by simpa using hu
  have hlen : t + 1 < P.length := hv.1
  have hut : u ≠ t := by
    intro hut
    subst u
    have hrow : (geom h).vertexAt t 1 = r := hhor.1
    (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))
  apply hv.2.2 u huP hut
  have hm_u := horizontalAt_midpoint_sums hhor
  have hm_t := horizontalAt_midpoint_sums htarget
  have eu := geom_vertexAt h (u := u) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)))
  have eu1 := geom_vertexAt h (u := u + 1) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)))
  have et := geom_vertexAt h (u := t) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)))
  have et1 := geom_vertexAt h (u := t + 1) hv.1
  constructor
  · unfold mid2
    rw [← eu, ← eu1, ← et, ← et1]
    simp only [Pi.add_apply]
    (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))
  · unfold mid2
    rw [← eu, ← eu1, ← et, ← et1]
    simp only [Pi.add_apply]
    (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))

/-- Convert an open-ray visibility conclusion for the pump obstacles back to frozen `Visible`.
The equal-row case uses prefix simplicity to exclude a repeated or reversed copy of the edge. -/
private theorem visible_of_open {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n t : ℕ} (h : PumpPrefix S P s i j n)
    (htn : t + 1 < n)
    (hsign : Tile.MW17.SignedAt (geom h) (axisSign s) t)
    (hqt : (pumpW P i j t).1 = (geom h).vertexAt t)
    (hqt1 : (pumpW P i j (t + 1)).1 = (geom h).vertexAt (t + 1))
    (hopen : VisibleFrom
      (pumpObstacles (fun u => (pumpW P i j u).1) (n - 1)) south
      ((geom h).vertexAt t) ((geom h).vertexAt (t + 1))) :
    Visible (pumpL P i j n) t := by
  have htarget := Tile.MW17.SignedAt.horizontalAt hsign
  refine ⟨?_, ?_, ?_⟩
  · simpa [HasGlue, pumpL_length] using htn
  · rw [ps_pumpL P (i := i) (j := j) (n := n) (t := t) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))),
      ps_pumpL P (i := i) (j := j) (n := n) (t := t + 1) htn,
      hqt, hqt1]
    exact hsign.2
  · intro u hu hut
    rintro ⟨hmx, hmy⟩
    have huN : u + 1 < n := by
      simpa [HasGlue, pumpL_length] using hu
    unfold mid2 at hmx hmy
    rw [ps_pumpL P (i := i) (j := j) (n := n) (t := u) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))),
      ps_pumpL P (i := i) (j := j) (n := n) (t := u + 1) huN,
      ps_pumpL P (i := i) (j := j) (n := n) (t := t) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))),
      ps_pumpL P (i := i) (j := j) (n := n) (t := t + 1) htn,
      hqt, hqt1] at hmx hmy
    simp only [Pi.add_apply] at hmx hmy
    have hadj := q_adj (h := h) (u := u)
    obtain ⟨r, hhor⟩ :=
      horizontalAt_of_adjacent_same_midX htarget hadj hmx
    have hm_u := horizontalAt_midpoint_sums hhor
    have hm_t := horizontalAt_midpoint_sums htarget
    have hrle : r ≤ (geom h).vertexAt t 1 := by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))
    rcases lt_or_eq_of_le hrle with hr | hr
    · obtain ⟨x, hx, hseg⟩ :=
        (southRay_hits_iff htarget hadj).mpr ⟨r, hr, hhor⟩
      exact hopen ((pumpW P i j u).1, (pumpW P i j (u + 1)).1)
        ⟨u, by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)), rfl⟩ x hx hseg
    · subst r
      rcases horizontalAt_same_edge hhor htarget with heq | heq
      · simp only [Prod.mk.injEq] at heq
        have hut' : u = t := h.simple u t (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)))
          (heq.1.trans hqt.symm)
        exact hut hut'
      · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
        have h1 : u = t + 1 := h.simple u (t + 1) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))) htn
          (heq.1.trans hqt1.symm)
        have h2 : u + 1 = t := h.simple (u + 1) t huN (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)))
          (heq.2.trans hqt.symm)
        (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))

/-- Positional part (a), before converting back to frozen `Visible`. -/
private theorem visible_inner_open {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n : ℕ} (h : PumpPrefix S P s i j n)
    {t : ℕ} (ht : t < j) (hvt : VSide P s t)
    (hcol : Side.lt s (ps P t 0) (ps P j 0)) :
    VisibleFrom (pumpObstacles (fun u => (pumpW P i j u).1) (n - 1)) south
      ((geom h).vertexAt t) ((geom h).vertexAt (t + 1)) := by
  have hsi := signedAt h h.vi.2
  have hsj := signedAt h h.vj.2
  have hst := signedAt h hvt.2
  have hvi := visibleAt_of_visible h hsi h.vi.1
  have hvj := visibleAt_of_visible h hsj h.vj.1
  have hvt' := visibleAt_of_visible h hst hvt.1
  have hdx : 0 < (axisSign s).coefficient *
      ((geom h).vertexAt j 0 - (geom h).vertexAt i 0) := by
    rw [geom_vertexAt h (u := j) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))), geom_vertexAt h (u := i) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)))]
    exact side_sub_pos h.ord
  have hxt : (axisSign s).coefficient * (geom h).vertexAt t 0 <
      (axisSign s).coefficient * (geom h).vertexAt j 0 := by
    rw [geom_vertexAt h (u := t) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))), geom_vertexAt h (u := j) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)))]
    exact side_mul_lt hcol
  exact Tile.MW17.pump_keeps_visible_signed (geom h) (axisSign s) h.hij
    (by simpa using h.hj) hsi hsj hvi hvj hdx
    (fun u => (pumpW P i j u).1) (q_prefix h) (q_period h)
    (K := n - 1) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))) (q_simple h) ht hst hvt' hxt

/-- (VIS), part (a): an earlier glue pointing the same way, visible in `P` and strictly
inward of glue `j`. -/
theorem visible_inner {S : System 2 Label} {P : List (PTile Label)} {s : Side}
    {i j n : ℕ} (h : PumpPrefix S P s i j n) {t : ℕ} (ht : t < j)
    (hvt : VSide P s t) (hcol : Side.lt s (ps P t 0) (ps P j 0)) :
    Visible (pumpL P i j n) t := by
  have hopen := visible_inner_open h ht hvt hcol
  exact visible_of_open h (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))) (signedAt h hvt.2)
    (q_prefix h t (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)))) (q_prefix h (t + 1) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)))) hopen

/-- (VIS) for glue `i`. -/
theorem visible_i {S : System 2 Label} {P : List (PTile Label)} {s : Side}
    {i j n : ℕ} (h : PumpPrefix S P s i j n) : Visible (pumpL P i j n) i := by
  exact visible_inner h h.hij h.vi h.ord

/-- (VIS), part (b): glue `j`. -/
theorem visible_j {S : System 2 Label} {P : List (PTile Label)} {s : Side}
    {i j n : ℕ} (h : PumpPrefix S P s i j n) : Visible (pumpL P i j n) j := by
  have hsi := signedAt h h.vi.2
  have hsj := signedAt h h.vj.2
  have hvj := visibleAt_of_visible h hsj h.vj.1
  have hopeni := visible_inner_open h h.hij h.vi h.ord
  have hjoin := Tile.MW17.pump_join_visible_pos (geom h) (axisSign s) h.hij
    (by simpa using h.hj) hsi hsj hvj
    (fun u => (pumpW P i j u).1) (q_prefix h) (q_period h)
    (K := n - 1) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))) hopeni
  rcases hjoin with ⟨hqj, hqj1, _, hopenj⟩
  exact visible_of_open h (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))) hsj hqj hqj1 hopenj

/-- A lowest crossing plus its stated output direction is whole-path visible. -/
private theorem visible_of_lowest_int {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n v : ℕ} {x2 : ℤ} (h : PumpPrefix S P s i j n)
    (hodd : Odd x2) (hv : VisibleGlueOn P x2 v)
    (hdir : OutputDir P v s.dir) : Visible P v := by
  have _hx2odd : Odd (mid2 P v 0) := by
    rw [hv.2.1]
    exact hodd
  have hsign := signedAt h hdir
  have htarget := Tile.MW17.SignedAt.horizontalAt hsign
  have hlenv : v + 1 < P.length := hv.1
  refine ⟨hv.1, ?_, ?_⟩
  · have hy := hsign.2
    rw [geom_vertexAt h (u := v) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))),
      geom_vertexAt h (u := v + 1) hv.1] at hy
    exact hy
  · intro u hu huv
    rintro ⟨hmx, hmyle⟩
    have hnotlt := hv.2.2 u hu huv (hmx.trans hv.2.1)
    have hlenu : u + 1 < P.length := hu
    have hmyeq : mid2 P u 1 = mid2 P v 1 := by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))
    have eu := geom_vertexAt h (u := u) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)))
    have eu1 := geom_vertexAt h (u := u + 1) hu
    have ev := geom_vertexAt h (u := v) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)))
    have ev1 := geom_vertexAt h (u := v + 1) hv.1
    have hmxG := hmx
    have hmyG := hmyeq
    unfold mid2 at hmxG hmyG
    rw [← eu, ← eu1, ← ev, ← ev1] at hmxG hmyG
    simp only [Pi.add_apply] at hmxG hmyG
    have huG : u + 1 < (geom h).vertices.length := by simpa using hu
    have hadj := (geom h).adjacent_vertexAt huG
    obtain ⟨r, hhor⟩ :=
      horizontalAt_of_adjacent_same_midX htarget hadj hmxG
    have hm_u := horizontalAt_midpoint_sums hhor
    have hm_v := horizontalAt_midpoint_sums htarget
    have hre : r = (geom h).vertexAt v 1 := by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))
    subst r
    rcases horizontalAt_same_edge hhor htarget with heq | heq
    · simp only [Prod.mk.injEq] at heq
      have hu0 : u < (geom h).vertices.length := by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))
      have hv0 : v < (geom h).vertices.length := by simpa using Nat.lt_of_succ_lt hv.1
      exact huv ((geom h).vertexAt_inj hu0 hv0 heq.1)
    · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
      have hu0 : u < (geom h).vertices.length := by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))
      have hu1 : u + 1 < (geom h).vertices.length := by simpa using hu
      have hv0 : v < (geom h).vertices.length := by simpa using Nat.lt_of_succ_lt hv.1
      have hv1 : v + 1 < (geom h).vertices.length := by simpa using hv.1
      have h1 := (geom h).vertexAt_inj hu0 hv1 heq.1
      have h2 := (geom h).vertexAt_inj hu1 hv0 heq.2
      (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))

/-- The lowest glue on an odd line inward of glue `j` stays lowest. -/
theorem lowest_preserved {S : System 2 Label} {P : List (PTile Label)} {s : Side}
    {i j n : ℕ} (h : PumpPrefix S P s i j n) {x2 : ℤ} {v : ℕ}
    (hodd : Odd x2) (hv : VisibleGlueOn P x2 v)
    (hdir : OutputDir P v s.dir) (hvj : v < j)
    (hcol : Side.lt s (ps P v 0) (ps P j 0)) :
    VisibleGlueOn (pumpL P i j n) x2 v := by
  have hvside : VSide P s v :=
    ⟨visible_of_lowest_int h hodd hv hdir, hdir⟩
  have hvis := visible_inner h hvj hvside hcol
  have hmidv : mid2 (pumpL P i j n) v 0 = x2 := by
    have hvx := hv.2.1
    unfold mid2 at hvx ⊢
    rw [ps_pumpL P (i := i) (j := j) (n := n) (t := v) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))),
      ps_pumpL P (i := i) (j := j) (n := n) (t := v + 1) (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))),
      pumpW_of_le P h.hij (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))), pumpW_of_le P h.hij (by (first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)))]
    simp only [Pi.add_apply]
    simpa [ps] using hvx
  refine ⟨hvis.1, hmidv, ?_⟩
  intro u hu huv hux
  intro hlow
  apply hvis.2.2 u hu huv
  exact ⟨hux.trans hmidv.symm, le_of_lt hlow⟩

end MW17.VIS

end

/- Lemmas.F12Search -/

section

namespace MW17

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry Tile.Blocks

open MW17.Pump MW17.PumpStop MW17.Turns

open MW17.Curve MW17.Planar

variable {Label : Type*} [DecidableEq Label]

private abbrev Outside (S : System 2 Label) (m : ℕ+) (N : ℕ) : Prop :=
  ∃ Q : List (PTile Label), GrowsFrom S S.seedState Q ∧
    ∃ a ∈ Q, a.1 ∉ simulationZone m N

private theorem tl_take_of_lt (W : List (PTile Label)) {n q : ℕ} (hq : q < n) :
    tl (W.take n) q = tl W q := by
  simp [tl, List.getD, List.getElem?_take_of_lt hq]

private theorem ps_take_of_lt (W : List (PTile Label)) {n q : ℕ} (hq : q < n) :
    ps (W.take n) q = ps W q := by
  exact congrArg Prod.fst (tl_take_of_lt W hq)

private theorem tl_drop (W : List (PTile Label)) (n q : ℕ) :
    tl (W.drop n) q = tl W (n + q) := by
  simp [tl, List.getD, List.getElem?_drop]

private theorem tl_map_of_lt (f : PTile Label → PTile Label)
    (W : List (PTile Label)) {q : ℕ} (hq : q < W.length) :
    tl (W.map f) q = f (tl W q) := by
  simp [tl, List.getD, hq]

private theorem tl_append_left (A B : List (PTile Label)) {q : ℕ}
    (hq : q < A.length) : tl (A ++ B) q = tl A q := by
  unfold tl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hq]

private theorem tl_append_right (A B : List (PTile Label)) (q : ℕ) :
    tl (A ++ B) (A.length + q) = tl B q := by
  unfold tl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _)]
  simp

private theorem ps_append_left (A B : List (PTile Label)) {q : ℕ}
    (hq : q < A.length) : ps (A ++ B) q = ps A q := by
  exact congrArg Prod.fst (tl_append_left A B hq)

private theorem ps_append_right (A B : List (PTile Label)) (q : ℕ) :
    ps (A ++ B) (A.length + q) = ps B q := by
  exact congrArg Prod.fst (tl_append_right A B q)

private theorem ps_append_last (A : List (PTile Label)) (z : PTile Label) :
    ps (A ++ [z]) A.length = z.1 := by
  have := ps_append_right A [z] 0
  simpa [ps, tl] using this

private theorem tl_eq_of_take_eq {A B : List (PTile Label)} {n q : ℕ}
    (h : A.take n = B.take n) (hq : q < n) : tl A q = tl B q := by
  have h' := congrArg (fun W : List (PTile Label) => W.getD q default) h
  simpa [tl, List.getD, List.getElem?_take_of_lt hq] using h'

private theorem tl_mem {W : List (PTile Label)} {q : ℕ} (hq : q < W.length) :
    tl W q ∈ W := by
  unfold tl
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq,
    Option.getD_some]
  exact List.getElem_mem hq

private theorem exists_tl_of_mem {W : List (PTile Label)} {a : PTile Label}
    (ha : a ∈ W) : ∃ q, q < W.length ∧ tl W q = a := by
  rw [List.mem_iff_getElem] at ha
  rcases ha with ⟨q, hq, rfl⟩
  refine ⟨q, hq, ?_⟩
  simp [tl, hq]

private theorem take_succ_tl (W : List (PTile Label)) {q : ℕ} (hq : q < W.length) :
    W.take (q + 1) = W.take q ++ [tl W q] := by
  apply List.ext_getElem
  · simp only [List.length_append, List.length_take, List.length_singleton]
    omega
  · intro r hr₁ hr₂
    by_cases hrq : r < q
    · simp [hrq, tl, hq]
    · have : r = q := by
        simp [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hq)] at hr₁
        omega
      subst r
      simp [tl, hq]

private theorem isPath_take {S : System 2 Label} {W : List (PTile Label)}
    (hW : IsPath S W) {n : ℕ} (hn : n ≤ W.length) : IsPath S (W.take n) := by
  have hlen : (W.take n).length = n := by simp [Nat.min_eq_left hn]
  constructor
  · intro q hq
    have hqW : q + 1 < W.length := by rw [hlen] at hq; omega
    simpa [tl_take_of_lt W (show q < n by omega), tl_take_of_lt W (show q + 1 < n by omega)]
      using hW.1 q hqW
  · intro a b ha hb hab
    rw [hlen] at ha hb
    apply hW.2 a b (by omega) (by omega)
    simpa [ps_take_of_lt W ha, ps_take_of_lt W hb] using hab

private theorem grows_take {S : System 2 Label} {α : S.State}
    {W : List (PTile Label)} (hW : GrowsFrom S α W)
    {n : ℕ} (hn0 : 0 < n) (hn : n ≤ W.length) :
    GrowsFrom S α (W.take n) := by
  rcases hW with ⟨hpath, hne, hvac, ⟨q, t, hq, hint⟩, hinv⟩
  have hlen : (W.take n).length = n := by simp [Nat.min_eq_left hn]
  refine ⟨isPath_take hpath hn, ?_, ?_, ?_, ?_⟩
  · intro hnil
    have := congrArg List.length hnil
    simp [hlen] at this
    omega
  · intro a ha
    exact hvac a (List.mem_of_mem_take ha)
  · refine ⟨q, t, hq, ?_⟩
    have h0 : tl (W.take n) 0 = tl W 0 := tl_take_of_lt W hn0
    rwa [h0]
  · intro a ha
    exact hinv a (List.mem_of_mem_take ha)

private theorem visibleGlueOn_take {W : List (PTile Label)} {x2 : ℤ} {q n : ℕ}
    (hq : VisibleGlueOn W x2 q) (hn : n ≤ W.length) (hqn : q + 1 < n) :
    VisibleGlueOn (W.take n) x2 q := by
  have hlen : (W.take n).length = n := by simp [Nat.min_eq_left hn]
  have hm : mid2 (W.take n) q = mid2 W q := by
    unfold mid2
    rw [ps_take_of_lt W (by omega), ps_take_of_lt W hqn]
  refine ⟨by unfold HasGlue; rw [hlen]; exact hqn, by rw [hm]; exact hq.2.1, ?_⟩
  intro r hr hrq hrx hrlt
  have hrn : r + 1 < n := by unfold HasGlue at hr; rwa [hlen] at hr
  have hrW : HasGlue W r := by unfold HasGlue; omega
  have hrm : mid2 (W.take n) r = mid2 W r := by
    unfold mid2
    rw [ps_take_of_lt W (by omega), ps_take_of_lt W hrn]
  exact hq.2.2 r hrW hrq (by rw [← hrm]; exact hrx) (by rw [← hm, ← hrm]; exact hrlt)

private theorem lowest_le {W : List (PTile Label)} {x2 : ℤ} {a b : ℕ}
    (ha : VisibleGlueOn W x2 a) (hb : HasGlue W b)
    (hbx : mid2 W b 0 = x2) : mid2 W a 1 ≤ mid2 W b 1 := by
  by_cases hab : a = b
  · subst b; exact le_rfl
  · exact not_lt.mp (ha.2.2 b hb (Ne.symm hab) hbx)

private theorem same_visible_take {S : System 2 Label} {m : ℕ+}
    {W P : List (PTile Label)} (h : SameVisibleGlueOnEll S m W P)
    {n : ℕ} (hn : n ≤ W.length)
    (hbefore : ∀ q, VisibleGlueOn P (ell2 S m) q → q + 1 < n) :
    SameVisibleGlueOnEll S m (W.take n) P := by
  rcases h with ⟨q, hqP, hqW⟩
  exact ⟨q, hqP, visibleGlueOn_take hqW hn (hbefore q hqP)⟩

private theorem isPath_append_one {S : System 2 Label}
    {W : List (PTile Label)} {z : PTile Label}
    (hW : IsPath S W) (hne : W ≠ [])
    (hint : Interacts S (tl W (W.length - 1)) z)
    (hfresh : ∀ a ∈ W, a.1 ≠ z.1) : IsPath S (W ++ [z]) := by
  have hpos : 0 < W.length := List.length_pos_of_ne_nil hne
  constructor
  · intro q hq
    by_cases hqi : q + 1 < W.length
    · simpa [tl_append_left W [z] (show q < W.length by omega),
        tl_append_left W [z] hqi] using hW.1 q hqi
    · have hqeq : q = W.length - 1 := by simp at hq; omega
      subst q
      rw [tl_append_left W [z] (show W.length - 1 < W.length by omega),
        show W.length - 1 + 1 = W.length + 0 by omega, tl_append_right W [z] 0]
      exact hint
  · intro a b ha hb hab
    simp only [List.length_append, List.length_singleton] at ha hb
    by_cases haW : a < W.length
    · by_cases hbW : b < W.length
      · apply hW.2 a b haW hbW
        simpa [ps_append_left W [z] haW, ps_append_left W [z] hbW] using hab
      · have hbEq : b = W.length := by omega
        subst b
        have hmem := tl_mem (W := W) haW
        have hnepos := hfresh (tl W a) hmem
        apply False.elim
        apply hnepos
        rw [ps_append_left W [z] haW, ps_append_last] at hab
        exact hab
    · have haEq : a = W.length := by omega
      subst a
      by_cases hbW : b < W.length
      · have hmem := tl_mem (W := W) hbW
        have hnepos := hfresh (tl W b) hmem
        apply False.elim
        apply hnepos
        rw [ps_append_left W [z] hbW, ps_append_last] at hab
        exact hab.symm
      · omega

private theorem grows_append_one {S : System 2 Label} {α : S.State}
    {W : List (PTile Label)} {z : PTile Label}
    (hW : GrowsFrom S α W)
    (hint : Interacts S (tl W (W.length - 1)) z)
    (hzvac : α.1 z.1 = none)
    (hfresh : ∀ a ∈ W, a.1 ≠ z.1)
    (hinv : z.2 ∈ S.tileSet) : GrowsFrom S α (W ++ [z]) := by
  rcases hW with ⟨hpath, hne, hvac, hanchor, htiles⟩
  refine ⟨isPath_append_one hpath hne hint hfresh, by simp [hne], ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hvac a ha
    · rw [List.mem_singleton] at ha
      subst ha
      exact hzvac
  · rcases hanchor with ⟨q, t, hq, hi⟩
    refine ⟨q, t, hq, ?_⟩
    have h0 : tl (W ++ [z]) 0 = tl W 0 :=
      tl_append_left W [z] (List.length_pos_of_ne_nil hne)
    rwa [h0]
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact htiles a ha
    · rw [List.mem_singleton] at ha
      subst ha
      exact hinv

private theorem contact_of_not_grows' {S : System 2 Label}
    {W : List (PTile Label)} {z : PTile Label}
    (hW : GrowsFrom S S.seedState W)
    (hint : Interacts S (tl W (W.length - 1)) z)
    (hinv : z.2 ∈ S.tileSet)
    (hbad : ¬ GrowsFrom S S.seedState (W ++ [z])) :
    S.seed z.1 ≠ none ∨ ∃ a ∈ W, a.1 = z.1 := by
  by_cases hs : S.seed z.1 = none
  · by_cases hf : ∃ a ∈ W, a.1 = z.1
    · exact Or.inr hf
    · exfalso
      exact hbad (grows_append_one hW hint hs
        (fun a ha hpos => hf ⟨a, ha, hpos⟩) hinv)
  · exact Or.inl hs

private theorem glue_eq_of_path {S : System 2 Label} {W : List (PTile Label)}
    (hW : IsPath S W) {a b : ℕ}
    (ha : HasGlue W a) (hb : HasGlue W b)
    (h0 : mid2 W a 0 = mid2 W b 0)
    (h1 : mid2 W a 1 = mid2 W b 1) : a = b := by
  have he : midP (ps W a) (ps W (a + 1)) =
      midP (ps W b) (ps W (b + 1)) := by
    rw [midP_eq_iff_mid2, midP_eq_iff_mid2, h0, h1]
  rcases midP_inj (nbr_of_isPath hW ha) (nbr_of_isPath hW hb) he with
      h | h
  · exact hW.2 a b (by unfold HasGlue at ha; omega)
      (by unfold HasGlue at hb; omega) h.1
  · have h₁ := hW.2 a (b + 1) (by unfold HasGlue at ha; omega)
      (by unfold HasGlue at hb; omega) h.1
    have h₂ := hW.2 (a + 1) b (by unfold HasGlue at ha; omega)
      (by unfold HasGlue at hb; omega) h.2
    omega

private theorem mid2_head_append (P R : List (PTile Label)) {k v : ℕ}
    (hk : k + 1 ≤ P.length) (hv : v < k) :
    mid2 (P.take (k + 1) ++ R) v = mid2 P v := by
  have hl : (P.take (k + 1)).length = k + 1 := by simp [Nat.min_eq_left hk]
  unfold mid2
  rw [ps_append_left _ _ (by omega : v < (P.take (k + 1)).length),
    ps_append_left _ _ (by omega : v + 1 < (P.take (k + 1)).length),
    ps_take_of_lt P (by omega), ps_take_of_lt P (by omega)]

private theorem lower_last_of_same_failure {S : System 2 Label} {m : ℕ+}
    {P W : List (PTile Label)} {z : PTile Label}
    (hW : GrowsFrom S S.seedState W)
    (hWz : GrowsFrom S S.seedState (W ++ [z]))
    (hsame : SameVisibleGlueOnEll S m W P)
    (hpre : ∀ v, VisibleGlueOn P (ell2 S m) v → mid2 W v = mid2 P v)
    (hnsame : ¬ SameVisibleGlueOnEll S m (W ++ [z]) P) :
    mid2 (W ++ [z]) (W.length - 1) 0 = ell2 S m ∧
      ∀ q, HasGlue P q → mid2 P q 0 = ell2 S m →
        mid2 (W ++ [z]) (W.length - 1) 1 < mid2 P q 1 := by
  rcases hsame with ⟨v, hvP, hvW⟩
  have hlen : 0 < W.length := List.length_pos_of_ne_nil hW.2.1
  have hvlen : v + 1 < W.length := hvW.1
  have hmOld : mid2 (W ++ [z]) v = mid2 W v := by
    unfold mid2
    rw [ps_append_left W [z] (by omega), ps_append_left W [z] hvlen]
  have hhide :
      mid2 (W ++ [z]) (W.length - 1) 0 = ell2 S m ∧
      mid2 (W ++ [z]) (W.length - 1) 1 ≤ mid2 W v 1 := by
    by_contra hno
    apply hnsame
    refine ⟨v, hvP, ?_⟩
    refine ⟨by unfold HasGlue; simp; omega, by rw [hmOld]; exact hvW.2.1, ?_⟩
    intro q hq hqv hqx hqy
    have hqbd : q < W.length := by unfold HasGlue at hq; simp at hq; omega
    by_cases hqold : q + 1 < W.length
    · have hmq : mid2 (W ++ [z]) q = mid2 W q := by
        unfold mid2
        rw [ps_append_left W [z] (by omega), ps_append_left W [z] hqold]
      have hqx' : mid2 W q 0 = ell2 S m := by rw [← congrFun hmq 0]; exact hqx
      have hqy' : mid2 W q 1 < mid2 W v 1 := by
        have e := congrFun hmq 1
        first
          | (rw [← e]; exact hqy)
          | (rw [← e, ← congrFun hmOld 1]; exact hqy)
      exact hvW.2.2 q hqold hqv hqx' hqy'
    · have hqeq : q = W.length - 1 := by omega
      subst q
      first
        | exact hno ⟨hqx, le_of_lt hqy⟩
        | exact hno ⟨hqx, by rw [← congrFun hmOld 1]; exact le_of_lt hqy⟩
  have hstrict :
      mid2 (W ++ [z]) (W.length - 1) 1 < mid2 W v 1 := by
    rcases lt_or_eq_of_le hhide.2 with h | h
    · exact h
    · have heq := glue_eq_of_path hWz.1
        (a := W.length - 1) (b := v)
        (by unfold HasGlue; simp; omega)
        (by unfold HasGlue; simp; omega)
        (by rw [hhide.1, hmOld]; exact hvW.2.1.symm)
        (by rw [h, hmOld])
      omega
  refine ⟨hhide.1, ?_⟩
  intro q hq hqx
  have hlow := lowest_le hvP hq hqx
  have hWP := congrFun (hpre v hvP) 1
  exact lt_of_lt_of_le (lt_of_lt_of_eq hstrict hWP) hlow

private theorem first_failure {p : ℕ → Prop} {n : ℕ} (hbad : ¬ p n) :
    ∃ r, r ≤ n ∧ ¬ p r ∧ ∀ q, q < r → p q := by
  classical
  have hex : ∃ r, r ≤ n ∧ ¬ p r := ⟨n, le_rfl, hbad⟩
  let r := Nat.find hex
  have hr := Nat.find_spec hex
  refine ⟨r, hr.1, hr.2, ?_⟩
  intro q hqr
  by_contra hnq
  exact (Nat.find_min hex hqr) ⟨by omega, hnq⟩

/-- A displacement of horizontal magnitude at least `3m` cannot keep two points of
height at least `2m` inside the width-`3m` vertical arm. -/
private theorem zone_shift_out (m : ℕ+) (N : ℕ) (c w : Pos)
    (hc : c ∈ simulationZone m N)
    (hc2 : 2 * (m : ℤ) ≤ c 1)
    (hcw2 : 2 * (m : ℤ) ≤ (c + w) 1)
    (hw : 3 * (m : ℤ) ≤ |w 0|) :
    c + w ∉ simulationZone m N := by
  intro hcw
  have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast m.pos
  simp only [simulationZone, Set.mem_setOf_eq, Pi.add_apply] at hc hcw
  simp only [Pi.add_apply] at hcw2
  have e3 : ((N : ℤ) + 3) * m = (N : ℤ) * m + 3 * m := by ring
  have e2 : ((N : ℤ) + 2) * m = (N : ℤ) * m + 2 * m := by ring
  have hcC : (N : ℤ) * m ≤ c 0 ∧
      c 0 ≤ ((N : ℤ) + 3) * m - 1 := by
    rcases hc with hA | hB | hC
    · omega
    · omega
    · exact ⟨hC.1, hC.2.1⟩
  have hcwC : (N : ℤ) * m ≤ c 0 + w 0 ∧
      c 0 + w 0 ≤ ((N : ℤ) + 3) * m - 1 := by
    rcases hcw with hA | hB | hC
    · omega
    · omega
    · exact ⟨hC.1, hC.2.1⟩
  by_cases h0 : 0 ≤ w 0
  · rw [abs_of_nonneg h0] at hw
    omega
  · have h0' : w 0 ≤ 0 := le_of_not_ge h0
    rw [abs_of_nonpos h0'] at hw
    omega

private theorem pair_dx {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} {s : Side} {i j : ℕ}
    (h : Lemma58Pair S m P s i j) :
    3 * (m : ℤ) ≤ |(ps P j - ps P i) 0| := by
  rcases h with ⟨hij, hj, hv, hgeom, hi, hjv, hs, hdy⟩
  have hj : j + 1 < P.length := hj
  simp only [Pi.sub_apply]
  cases s with
  | plus =>
      simp only at hgeom
      have hnonneg : 0 ≤ ps P j 0 - ps P i 0 := by omega
      rw [abs_of_nonneg hnonneg]
      exact hgeom.2
  | minus =>
      simp only at hgeom
      have hnonpos : ps P j 0 - ps P i 0 ≤ 0 := by omega
      rw [abs_of_nonpos hnonpos]
      simpa [sub_eq_add_neg, add_comm] using hgeom.2

private theorem pair_dy {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} {s : Side} {i j : ℕ}
    (h : Lemma58Pair S m P s i j) :
    |(ps P j - ps P i) 1| ≤ 3 * (m : ℤ) := by
  rcases h with ⟨_, _, _, _, _, _, _, hdy⟩
  simpa [Pi.sub_apply] using hdy

private theorem zone_of_growing_mem_without_threshold.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {W : List (PTile Label)} (hW : GrowsFrom S S.seedState W)
    {a : PTile Label} (ha : a ∈ W) : a.1 ∈ simulationZone m N := by
  obtain ⟨β, hβ, hplaced⟩ :=
    GrowsProduced.growsFrom_seed_producible S htemp hW
  apply hEP.zone_mem β hβ
  show β.1 a.1 ≠ none
  rw [hplaced a ha]
  exact Option.some_ne_none _

private theorem translate_outside_without_threshold.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {W : List (PTile Label)} (hW : GrowsFrom S S.seedState W)
    {a : PTile Label} (ha : a ∈ W) (w : Pos)
    (hsrc : 2 * (m : ℤ) ≤ a.1 1)
    (hdst : 2 * (m : ℤ) ≤ (a.1 + w) 1)
    (hw : 3 * (m : ℤ) ≤ |w 0|) :
    (trT w a).1 ∉ simulationZone m N := by
  change a.1 + w ∉ simulationZone m N
  exact zone_shift_out m N a.1 w
    (zone_of_growing_mem_without_threshold S htemp N m hEP hW ha) hsrc hdst hw

private theorem pair_ord {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} {s : Side} {i j : ℕ}
    (h : Lemma58Pair S m P s i j) : VIS.Side.lt s (ps P i 0) (ps P j 0) := by
  rcases h with ⟨_, _, _, hgeom, _, _, _, _⟩
  have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast m.pos
  cases s <;> simp only [VIS.Side.lt] at hgeom ⊢ <;> omega

private theorem output_x {P : List (PTile Label)} {q : ℕ} {s : Side}
    (h : OutputDir P q s.dir) :
    ps P (q + 1) 0 = ps P q 0 +
      (match s with | .plus => 1 | .minus => -1) := by
  have h0 := congrFun h.2 0
  cases s <;> simp only [Side.dir, east_step_zero, west_step_zero,
    Position.translate_apply] at h0 ⊢ <;> omega

private theorem visible_col_before_j {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} {s : Side} {i j q : ℕ}
    (hpair : Lemma58Pair S m P s i j)
    (hq : VisibleGlueOn P (ell2 S m) q)
    (hdir : OutputDir P q s.dir) : VIS.Side.lt s (ps P q 0) (ps P j 0) := by
  rcases hpair with ⟨hij, hj, hqbefore, hgeom, hi, hjv, hs, hdy⟩
  have hj : j + 1 < P.length := hj
  have hx := output_x hdir
  have hmpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast m.pos
  have hm : mid2 P q 0 = ps P q 0 + ps P (q + 1) 0 := rfl
  cases s with
  | plus =>
      simp only [VIS.Side.lt] at ⊢
      simp only at hgeom hx
      rw [hq.2.1] at hm
      omega
  | minus =>
      simp only [VIS.Side.lt] at ⊢
      simp only at hgeom hx
      rw [hq.2.1] at hm
      omega

private theorem ell2_isOdd (S : System 2 Label) (m : ℕ+) : Odd (ell2 S m) := by
  refine ⟨(S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 2 * (m : ℤ) + 1, ?_⟩
  unfold ell2
  ring

private theorem make_pumpPrefix {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} {s : Side} {i j n : ℕ}
    (hP : HSuccessful S m P) (hpair : Lemma58Pair S m P s i j)
    (hn : j + 2 ≤ n)
    (hsimple : ∀ u v, u < n → v < n →
      (pumpW P i j u).1 = (pumpW P i j v).1 → u = v) :
    VIS.PumpPrefix S P s i j n := by
  rcases hpair with ⟨hij, hj, hbefore, hgeom, hi, hjv, hs, hdy⟩
  have hj : j + 1 < P.length := hj
  exact ⟨hP.1.1, hij, hj, hi, hjv, pair_ord
    ⟨hij, hj, hbefore, hgeom, hi, hjv, hs, hdy⟩, hn, hsimple⟩

private theorem make_P4Data {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} {s : Side} {i j n : ℕ}
    (hP : HSuccessful S m P) (hvis : VisibleOnEllIn S m P s)
    (hpair : Lemma58Pair S m P s i j)
    (hn : j + 2 ≤ n)
    (hgrows : GrowsFrom S S.seedState (pumpL P i j n))
    (hlow : ∀ t, t < n → (pumpW P i j t).1 1 < hHeight m)
    (hinv : (pumpW P i j n).2 ∈ S.tileSet)
    (hstop : S.seed (pumpW P i j n).1 ≠ none ∨
      ∃ u, u ≤ j ∧ ps P u = (pumpW P i j n).1)
    (hsimple : ∀ u v, u < n → v < n →
      (pumpW P i j u).1 = (pumpW P i j v).1 → u = v) :
    LeafP4.P4Data S m P s i j n := by
  rcases hpair with ⟨hij, hj, hbefore, hgeom, hi, hjv, hglue, hdy⟩
  have hj : j + 1 < P.length := hj
  have hpp := make_pumpPrefix hP
    ⟨hij, hj, hbefore, hgeom, hi, hjv, hglue, hdy⟩ hn hsimple
  rcases hvis with ⟨q, hq, hqdir⟩
  have hqj : q < j := lt_trans (hbefore q hq) hij
  have hsame : SameVisibleGlueOnEll S m (pumpL P i j n) P := by
    refine ⟨q, hq, VIS.lowest_preserved hpp (ell2_isOdd S m) hq hqdir hqj ?_⟩
    exact visible_col_before_j
      ⟨hij, hj, hbefore, hgeom, hi, hjv, hglue, hdy⟩ hq hqdir
  exact
  { hP := hP
    hvis := ⟨q, hq, hqdir⟩
    pair := ⟨hij, hj, hbefore, hgeom, hi, hjv, hglue, hdy⟩
    hn := hn
    grows := hgrows
    low := hlow
    chain := pump_chain hP.1.1 hij hj hi.2 hjv.2 hglue
    inv := hinv
    stop := hstop
    simple := hsimple
    visI := VIS.visible_i hpp
    visJ := VIS.visible_j hpp
    same := hsame }

private theorem take_len (P : List (PTile Label)) {k : ℕ} (hk : k ≤ P.length) :
    (P.take k).length = k := by
  simp [Nat.min_eq_left hk]

private theorem ps_head_left (P R : List (PTile Label)) {k q : ℕ}
    (hk : k ≤ P.length) (hq : q < k) : ps (P.take k ++ R) q = ps P q := by
  rw [ps_append_left _ _ (by rw [take_len P hk]; exact hq), ps_take_of_lt P hq]

private theorem ps_head_right (P R : List (PTile Label)) {k : ℕ}
    (hk : k ≤ P.length) (q : ℕ) : ps (P.take k ++ R) (k + q) = ps R q := by
  have := ps_append_right (P.take k) R q
  rwa [take_len P hk] at this

private theorem tl_A_pump {A P : List (PTile Label)} {i j : ℕ}
    (hagree : A.take (j + 2) = pumpL P i j (j + 2)) {q : ℕ} (hq : q < j + 2) :
    tl A q = pumpW P i j q := by
  have h1 : tl (A.take (j + 2)) q = tl A q := tl_take_of_lt A hq
  rw [← h1, hagree]
  exact tl_pumpL P hq

private theorem output_diff {P : List (PTile Label)} {q q' : ℕ} {e : Direction 2}
    (h : OutputDir P q e) (h' : OutputDir P q' e) :
    ps P (q + 1) - ps P q = ps P (q' + 1) - ps P q' := by
  funext d
  have h1 := congrFun h.2 d
  have h2 := congrFun h'.2 d
  simp only [Position.translate_apply] at h1 h2
  simp only [Pi.sub_apply]
  omega

private theorem agreeA_of_memFam4 {S : System 2 Label} {m : ℕ+}
    {P A : List (PTile Label)} {s : Side} {i j n : ℕ}
    (hA : LeafP9.Fam4 S m P s i j n A) :
    A.take (j + 2) = pumpL P i j (j + 2) := by
  rcases hA with ⟨_, r, hjr, hrn, hrA, hagree, _, _, _⟩
  calc
    A.take (j + 2) = (A.take (r + 1)).take (j + 2) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    _ = ((pumpL P i j (n + 1)).take (r + 1)).take (j + 2) := by rw [hagree]
    _ = (pumpL P i j (n + 1)).take (j + 2) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    _ = pumpL P i j (j + 2) := by
      simp only [pumpL, ← List.map_take, List.take_range,
        Nat.min_eq_left (by omega : j + 2 ≤ n + 1)]

private def BackGood (S : System 2 Label) (m : ℕ+)
    (P A : List (PTile Label)) (i j q : ℕ) : Prop :=
  GrowsFrom S S.seedState
      (P.take (i + 1) ++ (LeafP8.back P A i j).take q) ∧
    SameVisibleGlueOnEll S m
      (P.take (i + 1) ++ (LeafP8.back P A i j).take q) P

private theorem back_length (P A : List (PTile Label)) (i j : ℕ) :
    (LeafP8.back P A i j).length = A.length - (j + 1) := by
  simp [LeafP8.back]

private theorem tl_back {P A : List (PTile Label)} {i j q : ℕ}
    (hq : q < (LeafP8.back P A i j).length) :
    tl (LeafP8.back P A i j) q =
      trT (ps P i - ps P j) (tl A (j + 1 + q)) := by
  unfold LeafP8.back at hq ⊢
  have hq' : q < (A.drop (j + 1)).length := by simpa using hq
  rw [tl_map_of_lt _ _ hq', tl_drop]

private theorem back_head_tile {P A : List (PTile Label)} {i j : ℕ}
    (hij : i < j)
    (hagree : A.take (j + 2) = pumpL P i j (j + 2)) :
    tl (LeafP8.back P A i j) 0 = tl P (i + 1) := by
  have hA : tl A (j + 1) = pumpW P i j (j + 1) :=
    tl_A_pump hagree (by omega)
  have hp := pumpW_period P hij (t := i + 1) (by omega)
  rw [show i + 1 + (j - i) = j + 1 by omega,
    pumpW_of_le P hij (show i + 1 ≤ j by omega)] at hp
  have hlen : 0 < (LeafP8.back P A i j).length := by
    rw [back_length]
    have := congrArg List.length hagree
    simp [pumpL_length] at this
    omega
  rw [tl_back hlen, hA, hp, trT_trT]
  have hv : delta P i j + (ps P i - ps P j) = 0 := by
    funext d
    simp [delta]
  rw [hv, trT_zero]

private theorem back_one_word {P A : List (PTile Label)} {i j : ℕ}
    (hij : i < j) (hj : j + 1 < P.length)
    (hagree : A.take (j + 2) = pumpL P i j (j + 2)) :
    P.take (i + 1) ++ (LeafP8.back P A i j).take 1 = P.take (i + 2) := by
  have hback : 0 < (LeafP8.back P A i j).length := by
    rw [back_length]
    have hlen := congrArg List.length hagree
    simp [pumpL_length] at hlen
    omega
  have hone : (LeafP8.back P A i j).take 1 =
      [tl (LeafP8.back P A i j) 0] := by
    simpa using take_succ_tl (LeafP8.back P A i j) hback
  rw [hone, back_head_tile hij hagree]
  have hi : i + 1 < P.length := by omega
  symm
  simpa [Nat.add_assoc] using take_succ_tl P hi

private theorem back_good_zero {S : System 2 Label} {m : ℕ+}
    {P A : List (PTile Label)} {s : Side} {i j : ℕ}
    (hP : HSuccessful S m P) (hvis : VisibleOnEllIn S m P s)
    (hpair : Lemma58Pair S m P s i j) : BackGood S m P A i j 0 := by
  rcases hvis with ⟨q, hq, hqdir⟩
  rcases hpair with ⟨hij, hj, hbefore, hgeom, hi, hjv, hsame, hdy⟩
  have hj : j + 1 < P.length := hj
  have hiP : i + 1 ≤ P.length := by omega
  have hgrow : GrowsFrom S S.seedState (P.take (i + 1)) :=
    grows_take hP.1 (by omega) hiP
  have hqprefix : VisibleGlueOn (P.take (i + 1)) (ell2 S m) q :=
    visibleGlueOn_take hq hiP (by have := hbefore q hq; omega)
  simpa [BackGood] using And.intro hgrow ⟨q, hq, hqprefix⟩

private theorem back_good_one {S : System 2 Label} {m : ℕ+}
    {P A : List (PTile Label)} {s : Side} {i j : ℕ}
    (hP : HSuccessful S m P) (hvis : VisibleOnEllIn S m P s)
    (hpair : Lemma58Pair S m P s i j)
    (hagree : A.take (j + 2) = pumpL P i j (j + 2)) :
    BackGood S m P A i j 1 := by
  rcases hvis with ⟨q, hq, hqdir⟩
  rcases hpair with ⟨hij, hj, hbefore, hgeom, hi, hjv, hsame, hdy⟩
  have hj : j + 1 < P.length := hj
  have hiP : i + 2 ≤ P.length := by omega
  have hword := back_one_word hij hj hagree
  have hgrow := grows_take hP.1 (n := i + 2) (by omega) hiP
  have hqprefix := visibleGlueOn_take hq hiP
    (by have := hbefore q hq; omega)
  rw [BackGood, hword]
  exact ⟨hgrow, ⟨q, hq, hqprefix⟩⟩

private theorem choose_back_cut {S : System 2 Label} {m : ℕ+}
    {P A : List (PTile Label)} {i j : ℕ}
    (h0 : BackGood S m P A i j 0)
    (h1 : BackGood S m P A i j 1)
    (hfull : ¬ BackGood S m P A i j (LeafP8.back P A i j).length) :
    ∃ L, 1 ≤ L ∧ L + 1 ≤ (LeafP8.back P A i j).length ∧
      BackGood S m P A i j L ∧ ¬ BackGood S m P A i j (L + 1) := by
  obtain ⟨r, hrlen, hrbad, hrmin⟩ := first_failure hfull
  have hr2 : 2 ≤ r := by
    by_contra h
    have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with rfl | rfl
    · exact hrbad h0
    · exact hrbad h1
  refine ⟨r - 1, by omega, by omega, hrmin (r - 1) (by omega), ?_⟩
  simpa [show r - 1 + 1 = r by omega] using hrbad

/-- Visibility of the retained cut glue under the backward translation. -/
private theorem back_visible_i {S : System 2 Label} {m : ℕ+}
    {P A : List (PTile Label)} {s : Side} {i j L : ℕ}
    (hpair : Lemma58Pair S m P s i j)
    (hagree : A.take (j + 2) = pumpL P i j (j + 2))
    (hvisA : Visible A j) (hL1 : 1 ≤ L)
    (hL : L ≤ (LeafP8.back P A i j).length) :
    Visible (P.take (i + 1) ++ (LeafP8.back P A i j).take L) i := by
  rcases hpair with ⟨hij, hj, hbefore, hgeom, hi, hjv, hsame, hdy⟩
  have hj : j + 1 < P.length := hj
  have hiP : i + 1 < P.length := by omega
  have hiP' : i + 1 ≤ P.length := by omega
  have hhead := back_head_tile hij hagree
  have hbacklen : ((LeafP8.back P A i j).take L).length = L := by
    simp [Nat.min_eq_left hL]
  have hAj : tl A j = tl P j := by
    rw [tl_A_pump hagree (by omega), pumpW_of_le P hij le_rfl]
  have hAj1 : ps A (j + 1) = ps P (j + 1) := by
    have h := congrArg Prod.fst (tl_A_pump hagree (show j + 1 < j + 2 by omega))
    exact h.trans (pump_succ_pos hij hi.2 hjv.2)
  have hpi : ps (P.take (i + 1) ++ (LeafP8.back P A i j).take L) i = ps P i :=
    ps_head_left P _ hiP' (by omega)
  have hps : ps (P.take (i + 1) ++ (LeafP8.back P A i j).take L) (i + 1) =
      ps P (i + 1) := by
    have h := ps_head_right P ((LeafP8.back P A i j).take L) hiP' 0
    rw [Nat.add_zero] at h
    rw [h, ps_take_of_lt _ (show 0 < L by omega)]
    exact congrArg Prod.fst hhead
  refine ⟨?_, ?_, ?_⟩
  · change i + 1 < (P.take (i + 1) ++ (LeafP8.back P A i j).take L).length
    rw [List.length_append, take_len P hiP', hbacklen]
    omega
  · rw [hpi, hps]
    exact hi.1.2.1
  · intro q hq hqi hhide
    have hqbd : q + 1 < i + 1 + L := by
      change q + 1 < (P.take (i + 1) ++ (LeafP8.back P A i j).take L).length at hq
      rw [List.length_append, take_len P hiP', hbacklen] at hq
      exact hq
    by_cases hqpre : q < i
    · have hmq : mid2 (P.take (i + 1) ++ (LeafP8.back P A i j).take L) q = mid2 P q :=
        mid2_head_append P _ hiP' hqpre
      have hmi : mid2 (P.take (i + 1) ++ (LeafP8.back P A i j).take L) i = mid2 P i := by
        unfold mid2
        rw [hpi, hps]
      exact hi.1.2.2 q (by unfold HasGlue; omega) (by omega)
        (by rw [← hmq, ← hmi]; exact hhide)
    · have hiq : i < q := by omega
      obtain ⟨t, rfl⟩ : ∃ t, q = i + 1 + t := ⟨q - (i + 1), by omega⟩
      have ht : t + 1 < L := by omega
      have htback : t + 1 < (LeafP8.back P A i j).length := by omega
      have hs0 := tl_back (P := P) (A := A) (i := i) (j := j) (q := t) (by omega)
      have hs1 := tl_back (P := P) (A := A) (i := i) (j := j) (q := t + 1) htback
      have e0 : ps (P.take (i + 1) ++ (LeafP8.back P A i j).take L) (i + 1 + t) =
          ps A (j + 1 + t) + (ps P i - ps P j) := by
        rw [ps_head_right P _ hiP', ps_take_of_lt _ (show t < L by omega)]
        exact congrArg Prod.fst hs0
      have e1 : ps (P.take (i + 1) ++ (LeafP8.back P A i j).take L) (i + 1 + t + 1) =
          ps A (j + 1 + t + 1) + (ps P i - ps P j) := by
        have h := ps_head_right P ((LeafP8.back P A i j).take L) hiP' (t + 1)
        refine h.trans ?_
        rw [ps_take_of_lt _ ht]
        exact congrArg Prod.fst hs1
      have hmidShift :
          mid2 (P.take (i + 1) ++ (LeafP8.back P A i j).take L) (i + 1 + t) =
            mid2 A (j + 1 + t) +
              ((ps P i - ps P j) + (ps P i - ps P j)) := by
        unfold mid2
        rw [e0, e1]
        abel
      have hdiff := output_diff hi.2 hjv.2
      have hcutShift :
          mid2 (P.take (i + 1) ++ (LeafP8.back P A i j).take L) i =
            mid2 A j + ((ps P i - ps P j) + (ps P i - ps P j)) := by
        unfold mid2
        rw [hpi, hps, show ps A j = ps P j from congrArg Prod.fst hAj, hAj1]
        funext d
        have hd := congrFun hdiff d
        simp only [Pi.add_apply, Pi.sub_apply] at hd ⊢
        omega
      have hsrc : HasGlue A (j + 1 + t) := by
        unfold HasGlue
        rw [back_length] at htback
        omega
      have hsrcne : j + 1 + t ≠ j := by omega
      apply hvisA.2.2 (j + 1 + t) hsrc hsrcne
      constructor
      · have h0 := hhide.1
        rw [hmidShift, hcutShift] at h0
        simp only [Pi.add_apply] at h0
        omega
      · have h1 := hhide.2
        rw [hmidShift, hcutShift] at h1
        simp only [Pi.add_apply] at h1
        omega

private theorem back_stop {S : System 2 Label} {m : ℕ+}
    {P A : List (PTile Label)} {i j L : ℕ}
    (hA : HSuccessful S m A)
    (hiP : i + 1 ≤ P.length)
    (hvlt : ∀ v, VisibleGlueOn P (ell2 S m) v → v < i)
    (hL1 : 1 ≤ L) (hL : L + 1 ≤ (LeafP8.back P A i j).length)
    (hgood : BackGood S m P A i j L)
    (hbad : ¬ BackGood S m P A i j (L + 1)) :
    (S.seed (tl (LeafP8.back P A i j) L).1 ≠ none ∨
        ∃ a ∈ P.take (i + 1) ++ (LeafP8.back P A i j).take L,
          a.1 = (tl (LeafP8.back P A i j) L).1) ∨
      (mid2 (P.take (i + 1) ++ (LeafP8.back P A i j).take (L + 1))
          (i + L) 0 = ell2 S m ∧
        ∀ q, HasGlue P q → mid2 P q 0 = ell2 S m →
          mid2 (P.take (i + 1) ++ (LeafP8.back P A i j).take (L + 1))
            (i + L) 1 < mid2 P q 1) := by
  let W := P.take (i + 1) ++ (LeafP8.back P A i j).take L
  let z := tl (LeafP8.back P A i j) L
  have htake := take_succ_tl (LeafP8.back P A i j) (show L < _ by omega)
  have hWz : P.take (i + 1) ++ (LeafP8.back P A i j).take (L + 1) = W ++ [z] := by
    simp only [W, z]
    rw [htake, List.append_assoc]
  have hsrc0 := tl_back (P := P) (A := A) (i := i) (j := j)
    (q := L - 1) (show L - 1 < _ by omega)
  have hsrc1 := tl_back (P := P) (A := A) (i := i) (j := j)
    (q := L) (show L < _ by omega)
  have hbl := hL
  rw [back_length] at hbl
  have hIntA := hA.1.1.1 (j + 1 + (L - 1)) (by omega)
  rw [show j + 1 + (L - 1) + 1 = j + 1 + L by omega] at hIntA
  have hplen : (P.take (i + 1)).length = i + 1 := take_len P hiP
  have hblen : ((LeafP8.back P A i j).take L).length = L := by
    simp [Nat.min_eq_left (by omega : L ≤ (LeafP8.back P A i j).length)]
  have hWlen : W.length = i + 1 + L := by
    simp only [W, List.length_append, hplen, hblen]
  have hInt : Interacts S (tl W (W.length - 1)) z := by
    have hlast : tl W (W.length - 1) = tl (LeafP8.back P A i j) (L - 1) := by
      simp only [W]
      rw [show (P.take (i + 1) ++ (LeafP8.back P A i j).take L).length - 1 =
          (P.take (i + 1)).length + (L - 1) by
        rw [List.length_append, hplen, hblen]; omega,
        tl_append_right, tl_take_of_lt _ (by omega)]
    rw [hlast, hsrc0]
    change Interacts S _ (tl (LeafP8.back P A i j) L)
    rw [hsrc1]
    exact interacts_translate (ps P i - ps P j) hIntA
  have hInv : z.2 ∈ S.tileSet := by
    change (tl (LeafP8.back P A i j) L).2 ∈ S.tileSet
    rw [hsrc1]
    have hmem : tl A (j + 1 + L) ∈ A := tl_mem (by omega)
    have h := hA.1.2.2.2.2 (tl A (j + 1 + L)) hmem
    exact h
  rw [hWz]
  by_cases hg : GrowsFrom S S.seedState (W ++ [z])
  · have hns : ¬ SameVisibleGlueOnEll S m (W ++ [z]) P := by
      intro hs
      apply hbad
      refine ⟨?_, ?_⟩
      · rw [hWz]; exact hg
      · rw [hWz]; exact hs
    have hlower := lower_last_of_same_failure hgood.1 hg hgood.2
      (fun v hv => mid2_head_append P _ hiP (hvlt v hv)) hns
    right
    rw [show i + L = W.length - 1 by omega]
    exact hlower
  · left
    exact contact_of_not_grows' hgood.1 hInt hInv hg

private theorem back_high_outside_without_threshold.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {P A : List (PTile Label)} {s : Side} {i j L : ℕ}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hP : HSuccessful S m P) (hA : HSuccessful S m A)
    (hpair : Lemma58Pair S m P s i j)
    (hgrows : GrowsFrom S S.seedState
      (P.take (i + 1) ++ (LeafP8.back P A i j).take L))
    (hhigh : ∃ a ∈ P.take (i + 1) ++ (LeafP8.back P A i j).take L,
      hHeight m ≤ a.1 1) : Outside S m N := by
  rcases hhigh with ⟨a, ha, hah⟩
  refine ⟨P.take (i + 1) ++ (LeafP8.back P A i j).take L, hgrows,
    a, ha, ?_⟩
  have hij : i < j := hpair.1
  have hjP : j + 1 < P.length := hpair.2.1
  rcases List.mem_append.mp ha with haP | haB
  · exfalso
    obtain ⟨q, hq, hqa⟩ := exists_tl_of_mem haP
    have hqi : q < i + 1 := lt_of_lt_of_le hq (List.length_take_le _ _)
    have hqP : q < P.length := lt_of_lt_of_le hq (List.length_take_le' _ _)
    rw [tl_take_of_lt P hqi] at hqa
    have hle := F9.height_le S m hbelow hP q hqP
    have hne : ps P q 1 ≠ hHeight m := by
      intro heq
      have := (hP.2 q hqP).1 heq
      omega
    have hay : a.1 1 = ps P q 1 := by rw [← hqa]; rfl
    omega
  · have haBack : a ∈ LeafP8.back P A i j := List.mem_of_mem_take haB
    obtain ⟨t, ht, hta⟩ := exists_tl_of_mem haBack
    have hsbound : j + 1 + t < A.length := by
      rw [back_length] at ht
      omega
    have htb := tl_back (P := P) (A := A) (i := i) (j := j) ht
    have hat : a = trT (ps P i - ps P j) (tl A (j + 1 + t)) := by
      rw [← hta, htb]
    have hsrcMem : tl A (j + 1 + t) ∈ A := tl_mem hsbound
    have hdy := pair_dy hpair
    have hdx := pair_dx hpair
    have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast m.pos
    have hbd := abs_le.mp hdy
    simp only [Pi.sub_apply] at hbd
    have hah' : 10 * (m : ℤ) ≤ a.1 1 := by
      unfold hHeight at hah
      exact hah
    have hay : a.1 1 = (tl A (j + 1 + t)).1 1 + (ps P i 1 - ps P j 1) := by
      rw [hat]; rfl
    have hsrcY : 2 * (m : ℤ) ≤ (tl A (j + 1 + t)).1 1 := by
      have := hbd.1
      omega
    have hdstY : 2 * (m : ℤ) ≤
        ((tl A (j + 1 + t)).1 + (ps P i - ps P j)) 1 := by
      simp only [Pi.add_apply, Pi.sub_apply]
      omega
    have hdx' : 3 * (m : ℤ) ≤ |(ps P i - ps P j) 0| := by
      simpa [abs_sub_comm, Pi.sub_apply] using hdx
    have hout := translate_outside_without_threshold S htemp N m hEP hA.1
      hsrcMem (ps P i - ps P j) hsrcY hdstY hdx'
    rw [hat]
    exact hout

private theorem back_full_outside_without_threshold.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {P A : List (PTile Label)} {s : Side} {i j : ℕ}
    (hA : HSuccessful S m A) (hpair : Lemma58Pair S m P s i j)
    (hagree : A.take (j + 2) = pumpL P i j (j + 2))
    (hgrows : GrowsFrom S S.seedState
      (P.take (i + 1) ++ LeafP8.back P A i j)) : Outside S m N := by
  have hAl : j + 2 ≤ A.length := by
    have := congrArg List.length hagree
    simp [pumpL_length] at this
    omega
  have hbl : 0 < (LeafP8.back P A i j).length := by
    rw [back_length]; omega
  have ht : (LeafP8.back P A i j).length - 1 < (LeafP8.back P A i j).length := by
    omega
  have hsrc : j + 1 + ((LeafP8.back P A i j).length - 1) = A.length - 1 := by
    rw [back_length]; omega
  have htb := tl_back (P := P) (A := A) (i := i) (j := j) ht
  rw [hsrc] at htb
  have hamem : tl (LeafP8.back P A i j) ((LeafP8.back P A i j).length - 1) ∈
      P.take (i + 1) ++ LeafP8.back P A i j :=
    List.mem_append_right _ (tl_mem ht)
  refine ⟨P.take (i + 1) ++ LeafP8.back P A i j, hgrows,
    tl (LeafP8.back P A i j) ((LeafP8.back P A i j).length - 1), hamem, ?_⟩
  have hsrcMem : tl A (A.length - 1) ∈ A := tl_mem (by omega)
  have hsrcY : ps A (A.length - 1) 1 = hHeight m :=
    (hA.2 (A.length - 1) (by omega)).2 (by omega)
  have hdy := pair_dy hpair
  have hdx := pair_dx hpair
  have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast m.pos
  have hbd := abs_le.mp hdy
  simp only [Pi.sub_apply] at hbd
  have hsrc2 : 2 * (m : ℤ) ≤ (tl A (A.length - 1)).1 1 := by
    change 2 * (m : ℤ) ≤ ps A (A.length - 1) 1
    rw [hsrcY]
    unfold hHeight
    omega
  have hdst2 : 2 * (m : ℤ) ≤
      ((tl A (A.length - 1)).1 + (ps P i - ps P j)) 1 := by
    have e : ((tl A (A.length - 1)).1 + (ps P i - ps P j)) 1 =
        ps A (A.length - 1) 1 + (ps P i 1 - ps P j 1) := rfl
    rw [e, hsrcY]
    unfold hHeight
    omega
  have hdx' : 3 * (m : ℤ) ≤ |(ps P i - ps P j) 0| := by
    simpa [abs_sub_comm, Pi.sub_apply] using hdx
  have hout := translate_outside_without_threshold S htemp N m hEP hA.1
    hsrcMem (ps P i - ps P j) hsrc2 hdst2 hdx'
  rw [htb]
  exact hout

private theorem agreed_prefix_of_append_take {α : Type*}
    (A D R : List α) {a : ℕ} (ha : a ≤ D.length) :
    (A ++ D.take a ++ R).take (A.length + a) =
      (A ++ D).take (A.length + a) := by
  have hlen : (D.take a).length = a := by
    simp [List.length_take, Nat.min_eq_left ha]
  calc
    (A ++ D.take a ++ R).take (A.length + a)
        = A ++ D.take a := by
            rw [show A.length + a = (A ++ D.take a).length by simp [hlen]]
            exact List.take_append_length
    _ = (A ++ D).take (A.length + a) := by
          symm
          simpa using (List.take_length_add_append (l₁ := A) (l₂ := D) a)

private theorem refactor_turn {S : System 2 Label} {m : ℕ+}
    {P D Rp : List (PTile Label)} {s : Side} {i a : ℕ}
    (hiP : i + 1 ≤ P.length) (ha : a + 2 ≤ D.length)
    (hU : HSuccessful S m
      (P.take (i + 1) ++ D.take (a + 1) ++ Rp))
    (hturn : TurnsFrom S s
      (P.take (i + 1) ++ D.take (a + 1) ++ Rp)
      (P.take (i + 1) ++ D)) :
    ∃ a' Sx, a' + 2 ≤ D.length ∧
      P.take (i + 1) ++ D.take (a + 1) ++ Rp =
        P.take (i + 1) ++ D.take (a' + 1) ++ Sx ∧
      TurnAt S s (P.take (i + 1) ++ D) (i + 1 + a') (tl Sx 0) ∧
      1 ≤ Sx.length := by
  rcases hturn with ⟨r, hrU, hagree, hlocal⟩
  have hplen : (P.take (i + 1)).length = i + 1 := take_len P hiP
  have hbase :
      (P.take (i + 1) ++ D.take (a + 1) ++ Rp).take (i + 1 + a + 1) =
        (P.take (i + 1) ++ D).take (i + 1 + a + 1) := by
    have h := agreed_prefix_of_append_take (P.take (i + 1)) D Rp
        (show a + 1 ≤ D.length by omega)
    rw [hplen] at h
    exact h
  have hrge : i + 1 + a ≤ r := by
    by_contra hlt
    have htile := tl_eq_of_take_eq hbase (show r + 1 < i + 1 + a + 1 by omega)
    cases s with
    | plus =>
        change RightTurnAt S (P.take (i + 1) ++ D) r
          (tl (P.take (i + 1) ++ D.take (a + 1) ++ Rp) (r + 1)) at hlocal
        rcases hlocal with ⟨_, _, _, _, hstrict⟩
        rw [htile] at hstrict
        simpa [ps] using hstrict
    | minus =>
        change LeftTurnAt S (P.take (i + 1) ++ D) r
          (tl (P.take (i + 1) ++ D.take (a + 1) ++ Rp) (r + 1)) at hlocal
        rcases hlocal with ⟨_, _, _, _, hstrict⟩
        rw [htile] at hstrict
        simpa [ps] using hstrict
  have hrRef : r + 1 < (P.take (i + 1) ++ D).length := by
    cases s <;> exact hlocal.2.1
  rw [List.length_append, hplen] at hrRef
  obtain ⟨a', ha'r⟩ : ∃ a', r = i + 1 + a' := ⟨r - (i + 1), by omega⟩
  subst ha'r
  obtain ⟨Sx, hSxdef⟩ : ∃ Sx, Sx = (P.take (i + 1) ++ D.take (a + 1) ++ Rp).drop (i + 1 + a' + 1) :=
    ⟨_, rfl⟩
  have ha' : a' + 2 ≤ D.length := by omega
  have hprefix : (P.take (i + 1) ++ D.take (a + 1) ++ Rp).take (i + 1 + a' + 1) =
      P.take (i + 1) ++ D.take (a' + 1) := by
    rw [hagree]
    have e : i + 1 + a' + 1 = (P.take (i + 1)).length + (a' + 1) := by
      rw [hplen]; omega
    rw [e]
    exact List.take_length_add_append (l₁ := P.take (i + 1)) (l₂ := D) (a' + 1)
  have hdecomp : P.take (i + 1) ++ D.take (a + 1) ++ Rp =
      P.take (i + 1) ++ D.take (a' + 1) ++ Sx := by
    rw [hSxdef, ← hprefix]
    exact (List.take_append_drop _ _).symm
  have hSx : 1 ≤ Sx.length := by
    rw [hSxdef, List.length_drop]
    omega
  have htl : tl Sx 0 = tl (P.take (i + 1) ++ D.take (a + 1) ++ Rp) (i + 1 + a' + 1) := by
    rw [hSxdef, tl_drop]
  refine ⟨a', Sx, ha', hdecomp, ?_, hSx⟩
  rw [htl]
  cases s <;> exact hlocal

private def ForwardGood (S : System 2 Label) (m : ℕ+)
    (P A Sx : List (PTile Label)) (i j L a t : ℕ) : Prop :=
  GrowsFrom S S.seedState
    (P.take (j + 1) ++
      LeafP9.fwd P i j ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take t)) ∧
  SameVisibleGlueOnEll S m
    (P.take (j + 1) ++
      LeafP9.fwd P i j ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take t)) P

private theorem di_eq_branchD (P A : List (PTile Label)) (i j L : ℕ) :
    LeafP9.di P A i j L = LeafP8.branchD P A i j L := by rfl

private theorem eq_of_tl {X Y : List (PTile Label)}
    (hl : X.length = Y.length)
    (ht : ∀ q, q < X.length → tl X q = tl Y q) : X = Y := by
  apply List.ext_getElem hl
  intro q hq hq'
  simpa [tl, List.getD, hq, hq'] using ht q hq

private theorem tl_append_take' {X Y : List (PTile Label)} {r q : ℕ}
    (hq : q < (X ++ Y.take r).length) :
    tl (X ++ Y.take r) q = tl (X ++ Y) q := by
  by_cases hx : q < X.length
  · rw [tl_append_left _ _ hx, tl_append_left _ _ hx]
  · have hx' : X.length ≤ q := by omega
    obtain ⟨u, rfl⟩ : ∃ u, q = X.length + u := ⟨q - X.length, by omega⟩
    have hqr : u < r := by
      simp only [List.length_append, List.length_take] at hq
      omega
    rw [tl_append_right, tl_append_right]
    exact tl_take_of_lt Y hqr

private theorem fwd_di_prefix {P A : List (PTile Label)} {i j L a : ℕ}
    (ha : a + 1 ≤ (LeafP9.di P A i j L).length) :
    LeafP9.fwd P i j ((LeafP9.di P A i j L).take (a + 1)) =
      (A.drop (j + 1)).take (a + 1) := by
  have hdi : (LeafP9.di P A i j L).length ≤ L + 1 := List.length_take_le _ _
  have haL : a + 1 ≤ L + 1 := le_trans ha hdi
  have h1 : (LeafP9.di P A i j L).take (a + 1) =
      (LeafP9.backW P A i j).take (a + 1) := by
    unfold LeafP9.di
    rw [List.take_take, Nat.min_eq_left haL]
  have hv : (ps P i - ps P j) + (ps P j - ps P i) = 0 := by
    funext d
    simp
  unfold LeafP9.fwd
  rw [h1]
  unfold LeafP9.backW
  rw [← List.map_take, List.map_map]
  have hfun : (trT (ps P j - ps P i) ∘ trT (ps P i - ps P j) :
      PTile Label → PTile Label) = id := by
    funext x
    simp only [Function.comp, id]
    rw [trT_trT, hv, trT_zero]
  rw [hfun, List.map_id]

private theorem forward_base_word {P A : List (PTile Label)} {i j L a : ℕ}
    (hij : i < j) (hjP : j + 1 ≤ P.length)
    (hagree : A.take (j + 2) = pumpL P i j (j + 2))
    (ha : a + 2 ≤ (LeafP9.di P A i j L).length) :
    P.take (j + 1) ++
      LeafP9.fwd P i j ((LeafP9.di P A i j L).take (a + 1)) =
      A.take (j + a + 2) := by
  have hAl : j + 2 ≤ A.length := by
    have := congrArg List.length hagree
    simp [pumpL_length] at this
    omega
  have hPA : P.take (j + 1) = A.take (j + 1) := by
    apply eq_of_tl
    · rw [take_len P hjP, take_len A (by omega)]
    · intro q hq
      rw [take_len P hjP] at hq
      rw [tl_take_of_lt P hq, tl_take_of_lt A hq, tl_A_pump hagree (by omega),
        pumpW_of_le P hij (by omega)]
  rw [fwd_di_prefix (show a + 1 ≤ _ by omega), hPA,
    show j + a + 2 = (j + 1) + (a + 1) by omega]
  exact (List.take_add (l := A) (i := j + 1) (j := a + 1)).symm

private theorem forward_good_zero {S : System 2 Label} {m : ℕ+}
    {P A Sx : List (PTile Label)} {s : Side} {i j L a : ℕ}
    (hA : HSuccessful S m A)
    (hpair : Lemma58Pair S m P s i j)
    (hagree : A.take (j + 2) = pumpL P i j (j + 2))
    (hsameA : SameVisibleGlueOnEll S m A P)
    (ha : a + 2 ≤ (LeafP9.di P A i j L).length) :
    ForwardGood S m P A Sx i j L a 0 := by
  rcases hpair with ⟨hij, hj, hbefore, _⟩
  have hj : j + 1 < P.length := hj
  have hword := forward_base_word (L := L) (a := a) hij (by omega) hagree ha
  have hlenA : j + a + 2 ≤ A.length := by
    have hdl : (LeafP9.di P A i j L).length ≤ (LeafP9.backW P A i j).length :=
      List.length_take_le' _ _
    have hbl : (LeafP9.backW P A i j).length = A.length - (j + 1) := by
      simp [LeafP9.backW]
    omega
  have hg := grows_take hA.1 (n := j + a + 2) (by omega) hlenA
  have hs := same_visible_take hsameA hlenA (by
    intro q hq
    have := hbefore q hq
    omega)
  unfold ForwardGood
  rw [List.take_zero, List.append_nil, hword]
  exact ⟨hg, hs⟩

private theorem choose_forward_cut {S : System 2 Label} {m : ℕ+}
    {P A Sx : List (PTile Label)} {i j L a : ℕ}
    (h0 : ForwardGood S m P A Sx i j L a 0)
    (hfull : ¬ ForwardGood S m P A Sx i j L a Sx.length) :
    ∃ t, t + 1 ≤ Sx.length ∧
      ForwardGood S m P A Sx i j L a t ∧
      ¬ ForwardGood S m P A Sx i j L a (t + 1) := by
  obtain ⟨r, hrlen, hrbad, hrmin⟩ := first_failure hfull
  have hr1 : 1 ≤ r := by
    by_contra h
    have : r = 0 := by omega
    subst r
    exact hrbad h0
  refine ⟨r - 1, by omega, hrmin (r - 1) (by omega), ?_⟩
  simpa [show r - 1 + 1 = r by omega] using hrbad

/-- Translation of the complete P8 member transfers visibility of glue `i` to glue `j`. -/
private theorem forward_visible_j {S : System 2 Label} {m : ℕ+}
    {P A U Sx : List (PTile Label)} {s : Side}
    {i j L a t : ℕ}
    (hpair : Lemma58Pair S m P s i j)
    (hagree : A.take (j + 2) = pumpL P i j (j + 2))
    (hUeq : U = P.take (i + 1) ++
      (LeafP9.di P A i j L).take (a + 1) ++ Sx)
    (hvisU : Visible U i)
    (ha : a + 2 ≤ (LeafP9.di P A i j L).length)
    (ht : t ≤ Sx.length) :
    Visible
      (P.take (j + 1) ++
        LeafP9.fwd P i j
          ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take t)) j := by
  rcases hpair with ⟨hij, hj, hbefore, hgeom, hi, hjv, hsame, hdy⟩
  have hj : j + 1 < P.length := hj
  have hjP : j + 1 ≤ P.length := by omega
  have hiP : i + 1 ≤ P.length := by omega
  obtain ⟨X, hXdef⟩ : ∃ X, X = (LeafP9.di P A i j L).take (a + 1) := ⟨_, rfl⟩
  rw [← hXdef] at hUeq ⊢
  have hXlen : X.length = a + 1 := by
    rw [hXdef]
    simp only [List.length_take]
    omega
  have hYlen : (X ++ Sx.take t).length = a + 1 + t := by
    simp only [List.length_append, List.length_take, hXlen]
    omega
  obtain ⟨C, hCdef⟩ : ∃ C, C = P.take (j + 1) ++
      LeafP9.fwd P i j (X ++ Sx.take t) := ⟨_, rfl⟩
  rw [← hCdef]
  have hfl : (LeafP9.fwd P i j (X ++ Sx.take t)).length = a + 1 + t := by
    unfold LeafP9.fwd
    rw [List.length_map, hYlen]
  have hClen : C.length = j + 1 + (a + 1 + t) := by
    rw [hCdef, List.length_append, take_len P hjP, hfl]
  have hUeq' : U = P.take (i + 1) ++ (X ++ Sx) := by
    rw [hUeq, List.append_assoc]
  have hUlen : U.length = i + 1 + (a + 1 + Sx.length) := by
    rw [hUeq', List.length_append, take_len P hiP, List.length_append, hXlen]
  have hUt : ∀ u, tl U (i + 1 + u) = tl (X ++ Sx) u := by
    intro u
    have h := tl_append_right (P.take (i + 1)) (X ++ Sx) u
    rw [take_len P hiP] at h
    rw [hUeq']
    exact h
  have hCt : ∀ u, u < a + 1 + t →
      tl C (j + 1 + u) = trT (ps P j - ps P i) (tl (X ++ Sx) u) := by
    intro u hu
    have h := tl_append_right (P.take (j + 1)) (LeafP9.fwd P i j (X ++ Sx.take t)) u
    rw [take_len P hjP] at h
    rw [hCdef, h]
    unfold LeafP9.fwd
    rw [tl_map_of_lt _ _ (by rw [hYlen]; exact hu), tl_append_take' (by rw [hYlen]; exact hu)]
  have hpsC : ∀ u, u < a + 1 + t →
      ps C (j + 1 + u) = ps U (i + 1 + u) + (ps P j - ps P i) := by
    intro u hu
    change (tl C (j + 1 + u)).1 = (tl U (i + 1 + u)).1 + (ps P j - ps P i)
    rw [hCt u hu, hUt u]
    rfl
  have hpsCj : ps C j = ps P j := by
    rw [hCdef]
    exact ps_head_left P _ hjP (by omega)
  have hpsUi : ps U i = ps P i := by
    rw [hUeq']
    exact ps_head_left P _ hiP (by omega)
  have hpsCj' : ps C j = ps U i + (ps P j - ps P i) := by
    rw [hpsCj, hpsUi]
    abel
  have hpsC1 : ps C (j + 1) = ps U (i + 1) + (ps P j - ps P i) := by
    have h := hpsC 0 (by omega)
    simpa only [Nat.add_zero] using h
  have hX0 : tl X 0 = tl P (i + 1) := by
    rw [hXdef, tl_take_of_lt _ (by omega : 0 < a + 1)]
    unfold LeafP9.di
    rw [tl_take_of_lt _ (by omega : 0 < L + 1)]
    exact back_head_tile hij hagree
  have hUi1 : ps U (i + 1) = ps P (i + 1) := by
    have h := hUt 0
    rw [Nat.add_zero, tl_append_left _ _ (by omega : 0 < X.length), hX0] at h
    exact congrArg Prod.fst h
  have hdiff := output_diff hi.2 hjv.2
  have hpsC1P : ps C (j + 1) = ps P (j + 1) := by
    rw [hpsC1, hUi1]
    funext d
    have hd := congrFun hdiff d
    simp only [Pi.add_apply, Pi.sub_apply] at hd ⊢
    omega
  refine ⟨?_, ?_, ?_⟩
  · change j + 1 < C.length
    omega
  · rw [hpsC1P, hpsCj]
    exact hjv.1.2.1
  · intro q hq hqj hhide
    have hq' : q + 1 < j + 1 + (a + 1 + t) := by
      change q + 1 < C.length at hq
      omega
    by_cases hqlt : q < j
    · have hmq : mid2 C q = mid2 P q := by
        rw [hCdef]
        exact mid2_head_append P _ hjP hqlt
      have hmj : mid2 C j = mid2 P j := by
        unfold mid2
        rw [hpsCj, hpsC1P]
      exact hjv.1.2.2 q (by unfold HasGlue; omega) (by omega)
        (by rw [← hmq, ← hmj]; exact hhide)
    · obtain ⟨u, rfl⟩ : ∃ u, q = j + 1 + u := ⟨q - (j + 1), by omega⟩
      have e1 := hpsC u (by omega)
      have e2 : ps C (j + 1 + u + 1) = ps U (i + 1 + u + 1) + (ps P j - ps P i) :=
        hpsC (u + 1) (by omega)
      have hmq : mid2 C (j + 1 + u) = mid2 U (i + 1 + u) +
          ((ps P j - ps P i) + (ps P j - ps P i)) := by
        unfold mid2
        rw [e1, e2]
        abel
      have hmj : mid2 C j = mid2 U i + ((ps P j - ps P i) + (ps P j - ps P i)) := by
        unfold mid2
        rw [hpsCj', hpsC1]
        abel
      have hrU : HasGlue U (i + 1 + u) := by
        change i + 1 + u + 1 < U.length
        omega
      rw [hmq, hmj] at hhide
      simp only [Pi.add_apply] at hhide
      exact hvisU.2.2 (i + 1 + u) hrU (by omega) ⟨by omega, by omega⟩

private theorem tl_fwdword (P X Sx : List (PTile Label)) (i j t u : ℕ)
    (hjP : j + 1 ≤ P.length) (hu : u < (X ++ Sx.take t).length) :
    tl (P.take (j + 1) ++ LeafP9.fwd P i j (X ++ Sx.take t)) (j + 1 + u) =
      trT (ps P j - ps P i) (tl (X ++ Sx) u) := by
  have h := tl_append_right (P.take (j + 1)) (LeafP9.fwd P i j (X ++ Sx.take t)) u
  rw [take_len P hjP] at h
  rw [h]
  unfold LeafP9.fwd
  rw [tl_map_of_lt _ _ hu, tl_append_take' hu]

private theorem forward_stop {S : System 2 Label} {m : ℕ+}
    {P A U Sx : List (PTile Label)} {i j L a t : ℕ}
    (hU : HSuccessful S m U)
    (hjP : j + 1 ≤ P.length)
    (hiP : i + 1 ≤ P.length)
    (hvlt : ∀ v, VisibleGlueOn P (ell2 S m) v → v < j)
    (hUeq : U = P.take (i + 1) ++
      (LeafP9.di P A i j L).take (a + 1) ++ Sx)
    (ha : a + 2 ≤ (LeafP9.di P A i j L).length)
    (ht : t + 1 ≤ Sx.length)
    (hgood : ForwardGood S m P A Sx i j L a t)
    (hbad : ¬ ForwardGood S m P A Sx i j L a (t + 1)) :
    (S.seed (trT (ps P j - ps P i) (tl Sx t)).1 ≠ none ∨
        ∃ b ∈ P.take (j + 1) ++
          LeafP9.fwd P i j
            ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take t),
          b.1 = (trT (ps P j - ps P i) (tl Sx t)).1) ∨
      (mid2 (P.take (j + 1) ++
          LeafP9.fwd P i j
            ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take (t + 1)))
          (j + a + t + 1) 0 = ell2 S m ∧
        ∀ q, HasGlue P q → mid2 P q 0 = ell2 S m →
          mid2 (P.take (j + 1) ++
            LeafP9.fwd P i j
              ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take (t + 1)))
            (j + a + t + 1) 1 < mid2 P q 1) := by
  obtain ⟨X, hXdef⟩ : ∃ X, X = (LeafP9.di P A i j L).take (a + 1) := ⟨_, rfl⟩
  unfold ForwardGood at hgood hbad
  rw [← hXdef] at hUeq hgood hbad ⊢
  have hXlen : X.length = a + 1 := by
    rw [hXdef]
    simp only [List.length_take]
    omega
  have ht' : t < Sx.length := by omega
  obtain ⟨W, hWdef⟩ : ∃ W, W = P.take (j + 1) ++ LeafP9.fwd P i j (X ++ Sx.take t) :=
    ⟨_, rfl⟩
  obtain ⟨z, hzdef⟩ : ∃ z, z = trT (ps P j - ps P i) (tl Sx t) := ⟨_, rfl⟩
  have hWz : P.take (j + 1) ++ LeafP9.fwd P i j (X ++ Sx.take (t + 1)) = W ++ [z] := by
    rw [hWdef, hzdef, take_succ_tl Sx ht']
    simp [LeafP9.fwd, List.map_append, List.append_assoc]
  have hYlen : (X ++ Sx.take t).length = a + 1 + t := by
    simp only [List.length_append, List.length_take, hXlen]
    omega
  have hWlen : W.length = j + 1 + (a + 1 + t) := by
    rw [hWdef, List.length_append, take_len P hjP]
    unfold LeafP9.fwd
    rw [List.length_map, hYlen]
  have hUeq' : U = P.take (i + 1) ++ (X ++ Sx) := by
    rw [hUeq, List.append_assoc]
  have hUlen : U.length = i + 1 + (a + 1 + Sx.length) := by
    rw [hUeq', List.length_append, take_len P hiP, List.length_append, hXlen]
  have hUt : ∀ u, tl U (i + 1 + u) = tl (X ++ Sx) u := by
    intro u
    have h := tl_append_right (P.take (i + 1)) (X ++ Sx) u
    rw [take_len P hiP] at h
    rw [hUeq']
    exact h
  have hIntU : Interacts S (tl U (i + 1 + (a + t))) (tl U (i + 1 + (a + t) + 1)) :=
    hU.1.1.1 (i + 1 + (a + t)) (by omega)
  have hInt : Interacts S (tl W (W.length - 1)) z := by
    have e : W.length - 1 = j + 1 + (a + t) := by omega
    have hlast : tl W (W.length - 1) =
        trT (ps P j - ps P i) (tl U (i + 1 + (a + t))) := by
      rw [e, hWdef, tl_fwdword P X Sx i j t (a + t) hjP (by omega), hUt]
    have hz : z = trT (ps P j - ps P i) (tl U (i + 1 + (a + t) + 1)) := by
      rw [hzdef, show i + 1 + (a + t) + 1 = i + 1 + (X.length + t) by omega, hUt,
        tl_append_right]
    rw [hlast, hz]
    exact interacts_translate (ps P j - ps P i) hIntU
  have hInv : z.2 ∈ S.tileSet := by
    have hmem : tl Sx t ∈ U := by
      rw [hUeq']
      exact List.mem_append_right _ (List.mem_append_right _ (tl_mem ht'))
    have h := hU.1.2.2.2.2 _ hmem
    rw [hzdef]
    exact h
  rw [hWz] at hbad ⊢
  rw [← hWdef] at hgood
  rw [← hWdef, ← hzdef]
  by_cases hg : GrowsFrom S S.seedState (W ++ [z])
  · have hns : ¬ SameVisibleGlueOnEll S m (W ++ [z]) P := by
      intro hs
      exact hbad ⟨hg, hs⟩
    have hlower := lower_last_of_same_failure hgood.1 hg hgood.2
      (fun v hv => by rw [hWdef]; exact mid2_head_append P _ hjP (hvlt v hv)) hns
    right
    rw [show j + a + t + 1 = W.length - 1 by omega]
    exact hlower
  · left
    exact contact_of_not_grows' hgood.1 hInt hInv hg

private theorem forward_high_outside_without_threshold.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {P A U Sx : List (PTile Label)} {s : Side}
    {i j L a t : ℕ}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hP : HSuccessful S m P) (hU : HSuccessful S m U)
    (hpair : Lemma58Pair S m P s i j)
    (hUeq : U = P.take (i + 1) ++
      (LeafP9.di P A i j L).take (a + 1) ++ Sx)
    (hgrows : GrowsFrom S S.seedState
      (P.take (j + 1) ++
        LeafP9.fwd P i j
          ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take t)))
    (hhigh : ∃ b ∈ P.take (j + 1) ++
        LeafP9.fwd P i j
          ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take t),
      hHeight m ≤ b.1 1) : Outside S m N := by
  rcases hhigh with ⟨b, hb, hbh⟩
  refine ⟨P.take (j + 1) ++
      LeafP9.fwd P i j
        ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take t),
    hgrows, b, hb, ?_⟩
  have hij : i < j := hpair.1
  have hjP : j + 1 < P.length := hpair.2.1
  rcases List.mem_append.mp hb with hbP | hbF
  · exfalso
    obtain ⟨q, hq, hqb⟩ := exists_tl_of_mem hbP
    have hqj : q < j + 1 := lt_of_lt_of_le hq (List.length_take_le _ _)
    have hqP : q < P.length := lt_of_lt_of_le hq (List.length_take_le' _ _)
    rw [tl_take_of_lt P hqj] at hqb
    have hle := F9.height_le S m hbelow hP q hqP
    have hne : ps P q 1 ≠ hHeight m := by
      intro heq
      have := (hP.2 q hqP).1 heq
      omega
    have hby : b.1 1 = ps P q 1 := by rw [← hqb]; rfl
    omega
  · unfold LeafP9.fwd at hbF
    rw [List.mem_map] at hbF
    obtain ⟨c, hc, rfl⟩ := hbF
    have hcU : c ∈ U := by
      rw [hUeq]
      rcases List.mem_append.mp hc with hc | hc
      · exact List.mem_append_left _ (List.mem_append_right _ hc)
      · exact List.mem_append_right _ (List.mem_of_mem_take hc)
    have hdy := pair_dy hpair
    have hdx := pair_dx hpair
    have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast m.pos
    have hbd := abs_le.mp hdy
    simp only [Pi.sub_apply] at hbd
    have hay : (trT (ps P j - ps P i) c).1 1 = c.1 1 + (ps P j 1 - ps P i 1) := rfl
    rw [hay] at hbh
    unfold hHeight at hbh
    have hsrcY : 2 * (m : ℤ) ≤ c.1 1 := by
      have := hbd.1
      omega
    have hdstY : 2 * (m : ℤ) ≤ (c.1 + (ps P j - ps P i)) 1 := by
      simp only [Pi.add_apply, Pi.sub_apply]
      omega
    exact translate_outside_without_threshold S htemp N m hEP hU.1 hcU
      (ps P j - ps P i) hsrcY hdstY hdx

private theorem forward_full_outside_without_threshold.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {P A U Sx : List (PTile Label)} {s : Side}
    {i j L a : ℕ}
    (hU : HSuccessful S m U)
    (hpair : Lemma58Pair S m P s i j)
    (hUeq : U = P.take (i + 1) ++
      (LeafP9.di P A i j L).take (a + 1) ++ Sx)
    (ha : a + 2 ≤ (LeafP9.di P A i j L).length)
    (hSx : 1 ≤ Sx.length)
    (hgrows : GrowsFrom S S.seedState
      (P.take (j + 1) ++
        LeafP9.fwd P i j
          ((LeafP9.di P A i j L).take (a + 1) ++ Sx))) : Outside S m N := by
  have hij : i < j := hpair.1
  have hjP : j + 1 < P.length := hpair.2.1
  have hUpos : 0 < U.length := List.length_pos_of_ne_nil hU.1.2.1
  have hlastU : ps U (U.length - 1) 1 = hHeight m :=
    (hU.2 (U.length - 1) (by omega)).2 (by omega)
  have hcSx : tl Sx (Sx.length - 1) ∈ Sx := tl_mem (by omega)
  have hcU : tl Sx (Sx.length - 1) ∈ U := by
    rw [hUeq]
    exact List.mem_append_right _ hcSx
  have hcLast : tl Sx (Sx.length - 1) = tl U (U.length - 1) := by
    rw [hUeq]
    have e : (P.take (i + 1) ++ (LeafP9.di P A i j L).take (a + 1) ++ Sx).length - 1 =
        (P.take (i + 1) ++ (LeafP9.di P A i j L).take (a + 1)).length +
          (Sx.length - 1) := by
      rw [List.length_append]; omega
    rw [e, tl_append_right]
  have hbF : trT (ps P j - ps P i) (tl Sx (Sx.length - 1)) ∈ LeafP9.fwd P i j
      ((LeafP9.di P A i j L).take (a + 1) ++ Sx) := by
    unfold LeafP9.fwd
    rw [List.mem_map]
    exact ⟨_, List.mem_append_right _ hcSx, rfl⟩
  have hbQ : trT (ps P j - ps P i) (tl Sx (Sx.length - 1)) ∈ P.take (j + 1) ++
      LeafP9.fwd P i j ((LeafP9.di P A i j L).take (a + 1) ++ Sx) :=
    List.mem_append_right _ hbF
  refine ⟨P.take (j + 1) ++
      LeafP9.fwd P i j ((LeafP9.di P A i j L).take (a + 1) ++ Sx),
    hgrows, _, hbQ, ?_⟩
  have hdy := pair_dy hpair
  have hdx := pair_dx hpair
  have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast m.pos
  have hbd := abs_le.mp hdy
  simp only [Pi.sub_apply] at hbd
  have hcy : (tl Sx (Sx.length - 1)).1 1 = hHeight m := by
    rw [hcLast]; exact hlastU
  have hsrcY : 2 * (m : ℤ) ≤ (tl Sx (Sx.length - 1)).1 1 := by
    rw [hcy]; unfold hHeight; omega
  have hdstY : 2 * (m : ℤ) ≤
      ((tl Sx (Sx.length - 1)).1 + (ps P j - ps P i)) 1 := by
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hcy]; unfold hHeight; omega
  exact translate_outside_without_threshold S htemp N m hEP hU.1 hcU
    (ps P j - ps P i) hsrcY hdstY hdx

/-- The full-visibility search depends on the shape facts, independently of the width threshold. -/
theorem lemma_5_10_fullvis_without_threshold_proof.{v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (P : List (PTile Label)) (hP : HSuccessful S m P)
    (s : Side) (hvis : VisibleOnEllIn S m P s)
    (i j : ℕ) (hij : Lemma58Pair S m P s i j) :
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
      Visible (P.take (k + 1) ++ D) k := by
  classical
  have hbelow := SeedBelow.seed_lt_hHeight S N m hEP
  rcases pump_stop m N hbelow hP hij with hout | hstop
  · exact Or.inl hout
  · rcases hstop with
      ⟨n, hn, hgrows, hnotgrow, hlow, hlastInt, hinv, hcontact, hsimple⟩
    have hP4 : LeafP4.P4Data S m P s i j n :=
      make_P4Data hP hvis hij hn hgrows hlow hinv hcontact hsimple
    by_cases hFam4 : ∃ A, LeafP9.Fam4 S m P s i j n A
    · have hfinPU := F9.pu_finite_instance_without_threshold S htemp N m hEP
      have hfinFam : {A : List (PTile Label) |
          LeafP9.Fam4 S m P s i j n A}.Finite :=
        hfinPU.subset (fun A hA => hA.1)
      obtain ⟨A, hmemA, hlatest⟩ :=
        Turns.exists_latest hfinFam ⟨hFam4.choose, hFam4.choose_spec⟩
      have hmemA0 := hmemA
      rcases hmemA with
        ⟨hA, rA, hjrA, hrAn, hrAlen, hagreeR, hturnA, hvisA, hsameA⟩
      have hagreeA : A.take (j + 2) = pumpL P i j (j + 2) :=
        agreeA_of_memFam4 hmemA0
      have hgood0 : BackGood S m P A i j 0 :=
        back_good_zero hP hvis hij
      have hgood1 : BackGood S m P A i j 1 :=
        back_good_one hP hvis hij hagreeA
      by_cases hbackFull : BackGood S m P A i j
          (LeafP8.back P A i j).length
      · have hword :
          P.take (i + 1) ++
              (LeafP8.back P A i j).take (LeafP8.back P A i j).length =
            P.take (i + 1) ++ LeafP8.back P A i j := by simp
        have hout := back_full_outside_without_threshold S htemp N m hEP hA hij hagreeA
          (by rw [← hword]; exact hbackFull.1)
        exact Or.inl hout
      · obtain ⟨L, hL1, hL, hgoodL, hbadL⟩ :=
          choose_back_cut hgood0 hgood1 hbackFull
        let W := P.take (i + 1) ++ (LeafP8.back P A i j).take L
        by_cases hhigh : ∃ a ∈ W, hHeight m ≤ a.1 1
        · exact Or.inl (back_high_outside_without_threshold S htemp N m hEP hbelow
            hP hA hij hgoodL.1 (by simpa [W] using hhigh))
        · have hlowW : NowhereHSuccessful m W := by
            intro a ha
            have hlt : a.1 1 < hHeight m := by
              by_contra hnlt
              exact hhigh ⟨a, ha, le_of_not_gt hnlt⟩
            exact ne_of_lt hlt
          have hiP0 : i + 1 ≤ P.length := by
            have h1 := hij.1
            have h2 : j + 1 < P.length := hij.2.1
            omega
          have hP8 : LeafP8.P8Data S m P A s i j L :=
          { hP := hP
            hvis := hvis
            pair := hij
            hA := hA
            agreeA := hagreeA
            visA := hvisA
            sameA := hsameA
            hL1 := hL1
            hL := hL
            grows := hgoodL.1
            low := by simpa [W] using hlowW
            same := hgoodL.2
            visI := back_visible_i hij hagreeA hvisA hL1 (by omega)
            stop := back_stop hA hiP0 hij.2.2.1 hL1 hL hgoodL hbadL }
          by_cases hFam8 : ∃ Rp a,
              a + 2 ≤ (LeafP8.branchD P A i j L).length ∧
              HSuccessful S m
                (P.take (i + 1) ++
                  (LeafP8.branchD P A i j L).take (a + 1) ++ Rp) ∧
              TurnsFrom S s
                (P.take (i + 1) ++
                  (LeafP8.branchD P A i j L).take (a + 1) ++ Rp)
                (P.take (i + 1) ++ LeafP8.branchD P A i j L) ∧
              Visible
                (P.take (i + 1) ++
                  (LeafP8.branchD P A i j L).take (a + 1) ++ Rp) i ∧
              SameVisibleGlueOnEll S m
                (P.take (i + 1) ++
                  (LeafP8.branchD P A i j L).take (a + 1) ++ Rp) P
          · rcases hFam8 with
              ⟨Rp, a0, ha0, hU0, hturn0, hvisU0, hsameU0⟩
            let U0 := P.take (i + 1) ++
              (LeafP8.branchD P A i j L).take (a0 + 1) ++ Rp
            have hiP : i + 1 ≤ P.length := by
              rcases hij with ⟨hijlt, hj, _, _, _, _, _, _⟩
              unfold HasGlue at hj
              omega
            have hturn0' : TurnsFrom S s U0
                (P.take (i + 1) ++ LeafP9.di P A i j L) := by
              simpa [U0, di_eq_branchD] using hturn0
            have hU0' : HSuccessful S m U0 := by simpa [U0] using hU0
            -- `refactor_turn` is height-parametric; its proof uses only `HSuccessful.1`.
            obtain ⟨a, Sx, ha, hUeq0, hturnU, hSx0⟩ :=
              refactor_turn (S := S) (m := m) (P := P)
                (D := LeafP9.di P A i j L) (Rp := Rp) (s := s)
                (i := i) (a := a0) hiP (by simpa [di_eq_branchD] using ha0)
                hU0' hturn0'
            let U := P.take (i + 1) ++
              (LeafP9.di P A i j L).take (a + 1) ++ Sx
            have hUeq : U = P.take (i + 1) ++
                (LeafP9.di P A i j L).take (a + 1) ++ Sx := rfl
            have hUorig : U = U0 := hUeq0.symm
            have hU : HSuccessful S m U := by rw [hUorig]; exact hU0'
            have hvisU : Visible U i := by rw [hUorig]; simpa [U0] using hvisU0
            have hsameU : SameVisibleGlueOnEll S m U P := by
              rw [hUorig]; simpa [U0] using hsameU0
            have hgoodF0 : ForwardGood S m P A Sx i j L a 0 :=
              forward_good_zero hA hij hagreeA hsameA ha
            by_cases hfwdFull : ForwardGood S m P A Sx i j L a Sx.length
            · have hout := forward_full_outside_without_threshold S htemp N m hEP hU hij
                hUeq ha hSx0 (by simpa using hfwdFull.1)
              exact Or.inl hout
            · obtain ⟨t, ht, hgoodT, hbadT⟩ :=
                choose_forward_cut hgoodF0 hfwdFull
              let V := P.take (j + 1) ++
                LeafP9.fwd P i j
                  ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take t)
              by_cases hhighV : ∃ b ∈ V, hHeight m ≤ b.1 1
              · exact Or.inl (forward_high_outside_without_threshold S htemp N m hEP
                  hbelow hP hU hij hUeq hgoodT.1 (by simpa [V] using hhighV))
              · have hlowV : NowhereHSuccessful m V := by
                  intro b hb
                  have hlt : b.1 1 < hHeight m := by
                    by_contra hnlt
                    exact hhighV ⟨b, hb, le_of_not_gt hnlt⟩
                  exact ne_of_lt hlt
                have hP9 : LeafP9.P9Data S m P A U Sx s i j n L a t :=
                { hP := hP
                  hvis := hvis
                  pair := hij
                  hn := hn
                  memA := hmemA0
                  latest := fun H hH => hlatest H hH
                  agreeA := hagreeA
                  hL := hL
                  ha := ha
                  hU := hUeq
                  memU := hU
                  turnU := by simpa [U] using hturnU
                  hSx := ht
                  visU := hvisU
                  sameU := hsameU
                  grows := hgoodT.1
                  low := by simpa [V] using hlowV
                  same := hgoodT.2
                  visJ := forward_visible_j hij hagreeA hUeq hvisU ha (by omega)
                  stop := forward_stop hU (by have : j + 1 < P.length := hij.2.1; omega) hiP
                    (fun v hv => lt_trans (hij.2.2.1 v hv) hij.1)
                    hUeq ha ht hgoodT hbadT }
                have hleaf := LeafP9.leaf hP9
                refine Or.inr ⟨j, Or.inr rfl,
                  LeafP9.branchD P A Sx i j L a t, ?_⟩
                simpa using hleaf
          · have hempty : ∀ (H : List (PTile Label)) (a : ℕ),
                a + 2 ≤ (LeafP8.branchD P A i j L).length →
                HSuccessful S m
                  (P.take (i + 1) ++
                    (LeafP8.branchD P A i j L).take (a + 1) ++ H) →
                TurnsFrom S s
                  (P.take (i + 1) ++
                    (LeafP8.branchD P A i j L).take (a + 1) ++ H)
                  (P.take (i + 1) ++ LeafP8.branchD P A i j L) →
                Visible
                  (P.take (i + 1) ++
                    (LeafP8.branchD P A i j L).take (a + 1) ++ H) i →
                SameVisibleGlueOnEll S m
                  (P.take (i + 1) ++
                    (LeafP8.branchD P A i j L).take (a + 1) ++ H) P → False := by
              intro H a ha hsucc hturn hvisH hsameH
              exact hFam8 ⟨H, a, ha, hsucc, hturn, hvisH, hsameH⟩
            have hleaf := LeafP8.leaf hP8 hempty
            refine Or.inr ⟨i, Or.inl rfl, LeafP8.branchD P A i j L, ?_⟩
            simpa using hleaf
    · have hleaf := LeafP4.leaf hP4 (by
        intro H r hH hjr hrn hrH hagree hturn hvisH hsameH
        apply hFam4
        refine ⟨H, hH, r, hjr, hrn, hrH, hagree, ?_, hvisH, hsameH⟩
        cases s <;> exact hturn)
      refine Or.inr ⟨j, Or.inr rfl, LeafP4.branchD P i j n, ?_⟩
      simpa using hleaf

end MW17

end

section
open MW17 Tile Tile.ATAM Tile.Geometry Tile.Blocks in
theorem solution.{v} :
    ∀ {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (P : List (PTile Label)) (hP : HSuccessful S m P)
    (s : Side) (hvis : VisibleOnEllIn S m P s)
    (i j : ℕ) (hij : Lemma58Pair S m P s i j),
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
      Visible (P.take (k + 1) ++ D) k :=
  @MW17.lemma_5_10_fullvis_without_threshold_proof
end
