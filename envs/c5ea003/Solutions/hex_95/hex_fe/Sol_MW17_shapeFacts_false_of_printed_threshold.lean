-- Prove2me | solution 1 for MW17.shapeFacts_false_of_printed_threshold
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-21T23:01:30.431581+00:00
-- url     : https://prove2.me/submissions/a6cf8d63-da4f-4433-9a16-ab961679fe1e

import Definitions.hex_e1.hex_e8.Def_MW17_defs
import Definitions.hex_be.hex_0a.Def_Tile_Geometry_Grid_r3
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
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
import Definitions.hex_70.hex_d2.Def_Tile_Simulation_IntrinsicUniversality_r3
import Definitions.hex_7d.hex_7b.Def_Tile_ATAM_System_r3
import Definitions.hex_31.hex_2f.Def_Tile_ATAM_Terminal_r3
import Definitions.hex_ad.hex_ef.Def_Tile_Simulation_Productions_r3
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.Range
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Int.Interval
import Definitions.hex_6a.hex_1e.Def_MW17_shape
import Definitions.hex_5c.hex_17.Def_Tile_ATAM_FiniteRun_r3
import Definitions.hex_d7.hex_6e.Def_Tile_ATAM_Ancestry_r3
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.CardEmbedding
import Theorems.hex_8b.hex_70.Thm_MW17_Final_shapeFacts_false_of_short_clearance

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

/- Tile.MW17.Setup -/

section

namespace Tile

namespace MW17

open ATAM Geometry Simulation

open Witness.FlippedL (point)

universe u v w

/-- **W7.**  Every legal system has a nonempty inventory, so `k ≥ 1`. -/
theorem inventory_nonempty {d : ℕ} {Label : Type v} [DecidableEq Label]
    (S : System d Label) : S.tileSet.Nonempty ∧ 0 < S.tileSet.card := by
  obtain ⟨p, hp⟩ := S.seed_isAssembly.nonempty
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hp
  have hmem : t ∈ S.tileSet := S.seed_usesOnly p t ht
  exact ⟨⟨t, hmem⟩, Finset.card_pos.mpr ⟨t, hmem⟩⟩

section Zone

variable {SimulatorLabel : Type v} [DecidableEq SimulatorLabel]
  {S : System 2 SimulatorLabel} {N : ℕ} {scale : ℕ+}
  {R : Blocks.Representation 2 2 scale (TileType 2 (GluePort SimulatorLabel))
    (TileType 2 (GluePort (Witness.FlippedL.Label.{u} N)))}

end Zone

end MW17

end Tile

end

/- Tile.MW17.Errata.SingletonInventory -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe v

private theorem singleton_mem_eq
    {Label : Type v} [DecidableEq Label]
    {S : System 2 Label} {tile candidate : TTy Label}
    (htiles : S.tileSet = {tile})
    (hcandidate : candidate ∈ S.tileSet) :
    candidate = tile := by
  rw [htiles, Finset.mem_singleton] at hcandidate
  exact hcandidate

private theorem exists_seed_axis_minimum
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (tile : TTy Label)
    (htiles : S.tileSet = {tile}) (axis : Fin 2) :
    ∃ base : Pos,
      S.seed base = some tile ∧
      base ∈ S.seed.support ∧
      ∀ position ∈ S.seed.support, base axis ≤ position axis := by
  classical
  obtain ⟨witness, hwitness⟩ := S.seed_isAssembly.nonempty
  let supportFinset : Finset Pos := S.seed_finite.toFinset
  have hnonempty : supportFinset.Nonempty := by
    refine ⟨witness, ?_⟩
    simpa [supportFinset] using
      (S.seed_finite.mem_toFinset.2 hwitness)
  obtain ⟨base, hbaseFinite, hminimum⟩ :=
    supportFinset.exists_min_image
      (fun position : Pos => position axis) hnonempty
  have hbaseSupport : base ∈ S.seed.support := by
    exact S.seed_finite.mem_toFinset.1 (by
      simpa [supportFinset] using hbaseFinite)
  obtain ⟨candidate, hcandidate⟩ :=
    Option.ne_none_iff_exists'.mp hbaseSupport
  have hcandidateEq : candidate = tile :=
    singleton_mem_eq htiles
      (S.seed_usesOnly base candidate hcandidate)
  subst candidate
  refine ⟨base, hcandidate, hbaseSupport, ?_⟩
  intro position hposition
  exact hminimum position (by
    simpa [supportFinset] using
      (S.seed_finite.mem_toFinset.2 hposition))

private def westPosition (base : Pos) (index : ℕ) : Pos :=
  ![base 0 - (index : ℤ), base 1]

private def southPosition (base : Pos) (index : ℕ) : Pos :=
  ![base 0, base 1 - (index : ℤ)]

@[simp]
private theorem westPosition_zero (base : Pos) :
    westPosition base 0 = base := by
  funext coordinate
  fin_cases coordinate <;> simp [westPosition]

@[simp]
private theorem southPosition_zero (base : Pos) :
    southPosition base 0 = base := by
  funext coordinate
  fin_cases coordinate <;> simp [southPosition]

private def westNode {Label : Type v}
    (base : Pos) (tile : TTy Label) (index : ℕ) :
    Pos × TTy Label :=
  (westPosition base index, tile)

private def southNode {Label : Type v}
    (base : Pos) (tile : TTy Label) (index : ℕ) :
    Pos × TTy Label :=
  (southPosition base index, tile)

private def westTail {Label : Type v}
    (base : Pos) (tile : TTy Label) (start count : ℕ) :
    List (Pos × TTy Label) :=
  (List.range' (start + 1) count).map (westNode base tile)

private def southTail {Label : Type v}
    (base : Pos) (tile : TTy Label) (start count : ℕ) :
    List (Pos × TTy Label) :=
  (List.range' (start + 1) count).map (southNode base tile)

private theorem west_route_step
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (base : Pos) (tile : TTy Label)
    (hbond :
      0 < bondStrength S.glue.interactionLaw tile tile east)
    (index : ℕ) :
    PositiveRouteStep S.glue.interactionLaw
      (westNode base tile index)
      (westNode base tile (index + 1)) := by
  refine ⟨east, ?_, hbond⟩
  funext coordinate
  fin_cases coordinate <;>
    simp [westNode, westPosition, east, Position.translate,
      Direction.step, AxisSign.coefficient]
  omega

private theorem south_route_step
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (base : Pos) (tile : TTy Label)
    (hbond :
      0 < bondStrength S.glue.interactionLaw tile tile north)
    (index : ℕ) :
    PositiveRouteStep S.glue.interactionLaw
      (southNode base tile index)
      (southNode base tile (index + 1)) := by
  refine ⟨north, ?_, hbond⟩
  funext coordinate
  fin_cases coordinate <;>
    simp [southNode, southPosition, north, Position.translate,
      Direction.step, AxisSign.coefficient]
  omega

private theorem west_tail_positive
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (base : Pos) (tile : TTy Label)
    (hbond :
      0 < bondStrength S.glue.interactionLaw tile tile east)
    (start count : ℕ) :
    PositiveLabeledPath S.glue.interactionLaw
      (westNode base tile start)
      (westTail base tile start count) := by
  induction count generalizing start with
  | zero =>
      simp only [westTail, List.range'_zero, List.map_nil]
      exact .nil _
  | succ count ih =>
      rw [westTail, List.range'_succ, List.map_cons]
      refine .cons (west_route_step S base tile hbond start) ?_
      simpa [westTail, Nat.add_assoc] using
        (ih (start := start + 1))

private theorem south_tail_positive
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (base : Pos) (tile : TTy Label)
    (hbond :
      0 < bondStrength S.glue.interactionLaw tile tile north)
    (start count : ℕ) :
    PositiveLabeledPath S.glue.interactionLaw
      (southNode base tile start)
      (southTail base tile start count) := by
  induction count generalizing start with
  | zero =>
      simp only [southTail, List.range'_zero, List.map_nil]
      exact .nil _
  | succ count ih =>
      rw [southTail, List.range'_succ, List.map_cons]
      refine .cons (south_route_step S base tile hbond start) ?_
      simpa [southTail, Nat.add_assoc] using
        (ih (start := start + 1))

private theorem west_tail_positions_nodup
    {Label : Type v} (base : Pos) (tile : TTy Label)
    (start count : ℕ) :
    ((westTail base tile start count).map Prod.fst).Nodup := by
  rw [westTail, List.map_map]
  apply List.Nodup.map_on _ List.nodup_range'
  intro left _ right _ hequal
  have hcoordinate := congrFun hequal (0 : Fin 2)
  simp [Function.comp_apply, westNode, westPosition] at hcoordinate
  omega

private theorem south_tail_positions_nodup
    {Label : Type v} (base : Pos) (tile : TTy Label)
    (start count : ℕ) :
    ((southTail base tile start count).map Prod.fst).Nodup := by
  rw [southTail, List.map_map]
  apply List.Nodup.map_on _ List.nodup_range'
  intro left _ right _ hequal
  have hcoordinate := congrFun hequal (1 : Fin 2)
  simp [Function.comp_apply, southNode, southPosition] at hcoordinate
  omega

private theorem west_tail_inventory
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (base : Pos) (tile : TTy Label)
    (htile : tile ∈ S.tileSet) (start count : ℕ) :
    ∀ node ∈ westTail base tile start count,
      node.2 ∈ S.tileSet := by
  intro node hnode
  rw [westTail] at hnode
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp hnode
  simpa [westNode] using htile

private theorem south_tail_inventory
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (base : Pos) (tile : TTy Label)
    (htile : tile ∈ S.tileSet) (start count : ℕ) :
    ∀ node ∈ southTail base tile start count,
      node.2 ∈ S.tileSet := by
  intro node hnode
  rw [southTail] at hnode
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp hnode
  simpa [southNode] using htile

private theorem west_tail_vacant
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (base : Pos) (tile : TTy Label)
    (hminimum :
      ∀ position ∈ S.seed.support, base 0 ≤ position 0)
    (start count : ℕ) :
    ∀ node ∈ westTail base tile start count,
      Configuration.Vacant S.seedState.1 node.1 := by
  intro node hnode
  rw [westTail] at hnode
  obtain ⟨index, hindex, rfl⟩ := List.mem_map.mp hnode
  have hindexLower : start + 1 ≤ index :=
    (List.mem_range'_1.mp hindex).1
  have hindexPositive : 0 < index := by omega
  have hindexPositiveInt : 0 < (index : ℤ) :=
    Int.natCast_pos.mpr hindexPositive
  unfold Configuration.Vacant
  change S.seedState.1 (westPosition base index) = none
  have hseedState : S.seedState.1 = S.seed := rfl
  rw [hseedState]
  by_contra hoccupied
  have hsupport : westPosition base index ∈ S.seed.support :=
    (Configuration.mem_support S.seed _).2 hoccupied
  have hminimal := hminimum _ hsupport
  simp [westPosition] at hminimal
  omega

private theorem south_tail_vacant
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (base : Pos) (tile : TTy Label)
    (hminimum :
      ∀ position ∈ S.seed.support, base 1 ≤ position 1)
    (start count : ℕ) :
    ∀ node ∈ southTail base tile start count,
      Configuration.Vacant S.seedState.1 node.1 := by
  intro node hnode
  rw [southTail] at hnode
  obtain ⟨index, hindex, rfl⟩ := List.mem_map.mp hnode
  have hindexLower : start + 1 ≤ index :=
    (List.mem_range'_1.mp hindex).1
  have hindexPositive : 0 < index := by omega
  have hindexPositiveInt : 0 < (index : ℤ) :=
    Int.natCast_pos.mpr hindexPositive
  unfold Configuration.Vacant
  change S.seedState.1 (southPosition base index) = none
  have hseedState : S.seedState.1 = S.seed := rfl
  rw [hseedState]
  by_contra hoccupied
  have hsupport : southPosition base index ∈ S.seed.support :=
    (Configuration.mem_support S.seed _).2 hoccupied
  have hminimal := hminimum _ hsupport
  simp [southPosition] at hminimal
  omega

private theorem range_endpoint_mem
    (start count : ℕ) (hcount : 0 < count) :
    start + count ∈ List.range' (start + 1) count := by
  rw [List.mem_range'_1]
  omega

private theorem west_endpoint_mem
    {Label : Type v} (base : Pos) (tile : TTy Label)
    (start count : ℕ) (hcount : 0 < count) :
    westNode base tile (start + count) ∈
      westTail base tile start count := by
  unfold westTail
  exact List.mem_map.mpr
    ⟨start + count, range_endpoint_mem start count hcount, rfl⟩

private theorem south_endpoint_mem
    {Label : Type v} (base : Pos) (tile : TTy Label)
    (start count : ℕ) (hcount : 0 < count) :
    southNode base tile (start + count) ∈
      southTail base tile start count := by
  unfold southTail
  exact List.mem_map.mpr
    ⟨start + count, range_endpoint_mem start count hcount, rfl⟩

private def escapeLength (m : ℕ+) : ℕ :=
  3 * (m : ℕ)

private theorem escapeLength_pos (m : ℕ+) :
    0 < escapeLength m := by
  unfold escapeLength
  have hm := m.pos
  omega

private theorem simulationZone_lower_bounds
    (m : ℕ+) (N : ℕ) {position : Pos}
    (hposition : position ∈ simulationZone m N) :
    -(m : ℤ) ≤ position 0 ∧ -(m : ℤ) ≤ position 1 := by
  simp only [simulationZone, Set.mem_setOf_eq] at hposition
  have hm : 0 < (m : ℤ) := by
    exact_mod_cast m.pos
  have hNm : 0 ≤ (N : ℤ) * (m : ℤ) :=
    mul_nonneg (Int.natCast_nonneg N) (le_of_lt hm)
  rcases hposition with hband | hrest
  · rcases hband with ⟨hx, _, hy, _⟩
    constructor <;> omega
  · rcases hrest with hleft | harm
    · rcases hleft with ⟨hx, _, hy, _⟩
      constructor <;> omega
    · rcases harm with ⟨hx, _, hy⟩
      constructor <;> omega

private theorem west_escape_below
    (m : ℕ+) (base : Pos)
    (hbase : base 0 < 2 * (m : ℤ)) :
    westPosition base (escapeLength m) 0 < -(m : ℤ) := by
  simp [westPosition, escapeLength]
  omega

private theorem south_escape_below
    (m : ℕ+) (base : Pos)
    (hbase : base 1 < 2 * (m : ℤ)) :
    southPosition base (escapeLength m) 1 < -(m : ℤ) := by
  simp [southPosition, escapeLength]
  omega

private theorem west_escape_not_mem_zone
    (N : ℕ) (m : ℕ+) (base : Pos)
    (hbase : base 0 < 2 * (m : ℤ)) :
    westPosition base (escapeLength m) ∉ simulationZone m N := by
  intro hzone
  have hlower := (simulationZone_lower_bounds m N hzone).1
  have hbelow := west_escape_below m base hbase
  omega

private theorem south_escape_not_mem_zone
    (N : ℕ) (m : ℕ+) (base : Pos)
    (hbase : base 1 < 2 * (m : ℤ)) :
    southPosition base (escapeLength m) ∉ simulationZone m N := by
  intro hzone
  have hlower := (simulationZone_lower_bounds m N hzone).2
  have hbelow := south_escape_below m base hbase
  omega

private theorem false_of_horizontal_self_bond
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+) (tile : TTy Label)
    (htiles : S.tileSet = {tile})
    (hshape : ShapeFacts S N m)
    (hbond :
      0 < bondStrength S.glue.interactionLaw tile tile east) :
    False := by
  obtain ⟨base, hbaseValue, hbaseSupport, hminimum⟩ :=
    exists_seed_axis_minimum S tile htiles (0 : Fin 2)
  have htile : tile ∈ S.tileSet := by
    rw [htiles]
    exact Finset.mem_singleton_self tile
  have hseedValue : S.seedState.1 base = some tile := by
    have hseedState : S.seedState.1 = S.seed := rfl
    rw [hseedState]
    exact hbaseValue
  have hchain :
      PositiveLabeledPath S.glue.interactionLaw
        (base, tile)
        (westTail base tile 0 (escapeLength m)) := by
    simpa [westNode] using
      (west_tail_positive S base tile hbond 0 (escapeLength m))
  obtain ⟨finish, hfinite, hplaced, _⟩ :=
    S.replayPositivePath htemp S.seedState (base, tile)
      (westTail base tile 0 (escapeLength m))
      hseedValue hchain
      (west_tail_positions_nodup base tile 0 (escapeLength m))
      (west_tail_inventory S base tile htile 0 (escapeLength m))
      (west_tail_vacant S base tile hminimum 0 (escapeLength m))
  have hendMem :
      westNode base tile (escapeLength m) ∈
        westTail base tile 0 (escapeLength m) := by
    simpa using
      (west_endpoint_mem base tile 0 (escapeLength m)
        (escapeLength_pos m))
  have hendValue :
      finish.1 (westPosition base (escapeLength m)) = some tile := by
    simpa [westNode] using
      (hplaced (westNode base tile (escapeLength m)) hendMem)
  have hendSupport :
      westPosition base (escapeLength m) ∈ finish.1.support := by
    exact (Configuration.mem_support finish.1 _).2 (by
      rw [hendValue]
      simp)
  have hproducible : S.Producible finish :=
    System.FiniteProduces.toProduces S hfinite
  have hzone :
      westPosition base (escapeLength m) ∈ simulationZone m N :=
    hshape.zone finish hproducible hendSupport
  have hbaseUpper : base 0 < 2 * (m : ℤ) :=
    (hshape.seedCage base hbaseSupport).2.1
  exact (west_escape_not_mem_zone N m base hbaseUpper) hzone

private theorem false_of_vertical_self_bond
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+) (tile : TTy Label)
    (htiles : S.tileSet = {tile})
    (hshape : ShapeFacts S N m)
    (hbond :
      0 < bondStrength S.glue.interactionLaw tile tile north) :
    False := by
  obtain ⟨base, hbaseValue, hbaseSupport, hminimum⟩ :=
    exists_seed_axis_minimum S tile htiles (1 : Fin 2)
  have htile : tile ∈ S.tileSet := by
    rw [htiles]
    exact Finset.mem_singleton_self tile
  have hseedValue : S.seedState.1 base = some tile := by
    have hseedState : S.seedState.1 = S.seed := rfl
    rw [hseedState]
    exact hbaseValue
  have hchain :
      PositiveLabeledPath S.glue.interactionLaw
        (base, tile)
        (southTail base tile 0 (escapeLength m)) := by
    simpa [southNode] using
      (south_tail_positive S base tile hbond 0 (escapeLength m))
  obtain ⟨finish, hfinite, hplaced, _⟩ :=
    S.replayPositivePath htemp S.seedState (base, tile)
      (southTail base tile 0 (escapeLength m))
      hseedValue hchain
      (south_tail_positions_nodup base tile 0 (escapeLength m))
      (south_tail_inventory S base tile htile 0 (escapeLength m))
      (south_tail_vacant S base tile hminimum 0 (escapeLength m))
  have hendMem :
      southNode base tile (escapeLength m) ∈
        southTail base tile 0 (escapeLength m) := by
    simpa using
      (south_endpoint_mem base tile 0 (escapeLength m)
        (escapeLength_pos m))
  have hendValue :
      finish.1 (southPosition base (escapeLength m)) = some tile := by
    simpa [southNode] using
      (hplaced (southNode base tile (escapeLength m)) hendMem)
  have hendSupport :
      southPosition base (escapeLength m) ∈ finish.1.support := by
    exact (Configuration.mem_support finish.1 _).2 (by
      rw [hendValue]
      simp)
  have hproducible : S.Producible finish :=
    System.FiniteProduces.toProduces S hfinite
  have hzone :
      southPosition base (escapeLength m) ∈ simulationZone m N :=
    hshape.zone finish hproducible hendSupport
  have hbaseUpper : base 1 < 2 * (m : ℤ) :=
    (hshape.seedCage base hbaseSupport).2.2.2
  exact (south_escape_not_mem_zone N m base hbaseUpper) hzone

private theorem planar_self_bond_zero
    {PortState : Type*}
    (law : Model.InteractionLaw PortState)
    (tile : TileType 2 PortState)
    (heast : ¬0 < bondStrength law tile tile east)
    (hnorth : ¬0 < bondStrength law tile tile north)
    (direction : Direction 2) :
    bondStrength law tile tile direction = 0 := by
  have heastZero : bondStrength law tile tile east = 0 :=
    Nat.eq_zero_of_not_pos heast
  have hnorthZero : bondStrength law tile tile north = 0 :=
    Nat.eq_zero_of_not_pos hnorth
  rcases direction with ⟨axis, sign⟩
  fin_cases axis <;> cases sign
  · calc
      bondStrength law tile tile ⟨0, .negative⟩ =
          bondStrength law tile tile east := by
        simpa [east, Direction.opposite, AxisSign.opposite] using
          (bondStrength_reverse law tile tile east)
      _ = 0 := heastZero
  · simpa [east] using heastZero
  · calc
      bondStrength law tile tile ⟨1, .negative⟩ =
          bondStrength law tile tile north := by
        simpa [north, Direction.opposite, AxisSign.opposite] using
          (bondStrength_reverse law tile tile north)
      _ = 0 := hnorthZero
  · simpa [north] using hnorthZero

private theorem seed_terminal_of_no_self_bonds
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (tile : TTy Label) (htiles : S.tileSet = {tile})
    (hzero : ∀ direction : Direction 2,
      bondStrength S.glue.interactionLaw tile tile direction = 0) :
    S.Terminal S.seedState := by
  apply (S.terminal_iff_no_canAttach S.seedState).2
  intro position candidate hattach
  have hcandidateEq : candidate = tile :=
    singleton_mem_eq htiles hattach.1
  subst candidate
  have hstrength :
      attachmentStrength S.glue.interactionLaw
        S.seedState.1 position tile = 0 := by
    unfold attachmentStrength
    apply Finset.sum_eq_zero
    intro direction _
    unfold contribution
    cases hneighbor :
        S.seedState.1
          (Position.translate direction.step position) with
    | none =>
        rfl
    | some neighbor =>
        have hneighborMem : neighbor ∈ S.tileSet :=
          S.seedState.2.1 _ _ hneighbor
        have hneighborEq : neighbor = tile :=
          singleton_mem_eq htiles hneighborMem
        subst neighbor
        exact hzero direction
  have hthreshold := hattach.2.2
  rw [htemp, hstrength] at hthreshold
  omega

private theorem false_of_seed_terminal
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (hshape : ShapeFacts S N m)
    (hterminal : S.Terminal S.seedState) :
    False := by
  let topBlock : Pos := ![((N : ℤ) + 1), 10]
  have htop :
      (extract m S.seedState.1 topBlock).support.Nonempty := by
    simpa [topBlock] using
      (hshape.terminalTop S.seedState
        S.seed_producible hterminal)
  obtain ⟨position, hcell, hoccupied⟩ :=
    (extract_support_nonempty_iff m S.seedState.1 topBlock).mp htop
  have hseedState : S.seedState.1 = S.seed := rfl
  have hseedOccupied : position ∈ S.seed.support := by
    rw [← hseedState]
    exact hoccupied
  have hyUpper : position 1 < 2 * (m : ℤ) :=
    (hshape.seedCage position hseedOccupied).2.2.2
  have hindex : blockIndex m position = topBlock :=
    (mem_cells_iff m topBlock position).mp hcell
  have hyIndex : blockIndex m position (1 : Fin 2) = 10 := by
    have hcoordinate := congrFun hindex (1 : Fin 2)
    simpa [topBlock] using hcoordinate
  have hyLower :=
    (coordinate_bounds_of_blockIndex_eq
      m position (1 : Fin 2) 10 hyIndex).1
  have hm : 0 < (m : ℤ) := by
    exact_mod_cast m.pos
  simp [scaleInt] at hyLower
  omega

theorem shapeFacts_false_of_singleton_inventory
    {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+) (hcard : S.tileSet.card = 1)
    (hshape : ShapeFacts S N m) : False := by
  obtain ⟨tile, htiles⟩ := Finset.card_eq_one.mp hcard
  by_cases heast :
      0 < bondStrength S.glue.interactionLaw tile tile east
  · exact false_of_horizontal_self_bond
      S htemp N m tile htiles hshape heast
  by_cases hnorth :
      0 < bondStrength S.glue.interactionLaw tile tile north
  · exact false_of_vertical_self_bond
      S htemp N m tile htiles hshape hnorth
  have hzero : ∀ direction : Direction 2,
      bondStrength S.glue.interactionLaw tile tile direction = 0 := by
    intro direction
    exact planar_self_bond_zero
      S.glue.interactionLaw tile heast hnorth direction
  have hterminal : S.Terminal S.seedState :=
    seed_terminal_of_no_self_bonds S htemp tile htiles hzero
  exact false_of_seed_terminal S N m hshape hterminal

end MW17

end

/- Lemmas.TenBound -/

section

namespace MW17.TenBound

/-- Sampling exactly 3*K*m+1 columns needs only the shorter clearance; the
printed bound supplies it for every positive scale once K is at least two. -/
theorem short_window_clearance_of_ten (K m N : ℕ)
    (hK : 2 ≤ K) (hm : 1 ≤ m) (hN : 10 * K ≤ N) :
    K * (6 * m + 1) + 2 * m + 3 < N * m := by
  have hKz : (2 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
  have hmz : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hNz : (10 : ℤ) * (K : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have hNm := mul_le_mul_of_nonneg_right hNz (Int.natCast_nonneg m)
  have hprod : 0 ≤ ((K : ℤ) - 2) * ((m : ℤ) - 1) :=
    mul_nonneg (sub_nonneg.mpr hKz) (sub_nonneg.mpr hmz)
  have hclear :
      (K : ℤ) * (6 * (m : ℤ) + 1) + 2 * (m : ℤ) + 3 <
        (N : ℤ) * (m : ℤ) := by
    nlinarith
  exact_mod_cast hclear

end MW17.TenBound

end

/- Lemmas.Thm61Core -/

section

namespace MW17.Final

open Tile Tile.ATAM Tile.Blocks MW17

universe u v

end MW17.Final

namespace MW17

universe v

/-- The printed threshold supplies the common core. The singleton case uses
finite west/south replay; every larger inventory uses short clearance. -/
theorem shapeFacts_false_of_printed_threshold_proof {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 10 * S.tileSet.card ≤ N) (m : ℕ+)
    (hshape : ShapeFacts S N m) : False := by
  have hKpos : 0 < S.tileSet.card := (Tile.MW17.inventory_nonempty S).2
  by_cases hKone : S.tileSet.card = 1
  · exact shapeFacts_false_of_singleton_inventory S htemp N m hKone hshape
  · have hKtwo : 2 ≤ S.tileSet.card := by omega
    exact Final.shapeFacts_false_of_short_clearance S htemp N m
      (TenBound.short_window_clearance_of_ten S.tileSet.card (m : ℕ) N hKtwo m.pos hN)
      hshape

end MW17

end

section
universe v
open MW17 in
theorem solution :
    ∀ {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 10 * S.tileSet.card ≤ N) (m : ℕ+)
    (hshape : ShapeFacts S N m),
    False :=
  @MW17.shapeFacts_false_of_printed_threshold_proof
end
