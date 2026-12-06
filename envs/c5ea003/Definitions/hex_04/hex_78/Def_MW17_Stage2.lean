-- Prove2me | Definitions.hex_04.hex_78.Def_MW17_Stage2
-- name    : MW17_Stage2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T06:11:35.85814+00:00
-- url     : https://prove2.me/theorems/0478b296-d6ac-4c39-a4df-106e23c806fd
-- title:
--   Meunier–Woods 2017: literal Stage 2 type support
-- statement:
--   Transparent type support for the repaired Meunier–Woods 2017 Section 6 proof interfaces. Preserves the native path, polygon, visibility and record data. The two generic lattice-path structural facts vertexAt_eq and adjacent_vertexAt are retained because the transparent closed-walk construction uses them. They also occur as two conjuncts of the geometry interface node; Y_low is a native data projection. This layer does not claim fifteen new geometric proofs.
-- source:
--   Meunier and Woods (2017), Section 6; accepted Lean source 174d2852289347edeba5ae40307cba3e7e2fc072; exact type layer SHA-256 cca83b669f53d2c4c10bee70a1b2c4fff74bfa758673ce2623d91bb8e9931099

import Definitions.hex_e1.hex_e8.Def_MW17_defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/- Minimal literal TYPE support at174d285; publication HOLD.
Only proof commands transitively needed by definition values are retained.
See type-manifest/layer-source-manifest.json for command-level provenance. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Original source header (imports hoisted):
import Definitions.Def_MW17_defs
import Mathlib.Computability.TuringMachine.PostTuringMachine
-/
/- Literal selected source commands: Definitions.Def_MW17_shape -/
section
namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

/-- The exact three facts consumed by the Theorem 6.1 proof after refactoring away from
`EquivalentProductions` (this is the structure `MW17.ShapeHyp` of ASSIGN-613-9, renamed).

Z: every producible source tile is in the simulation zone.
Seed: every seed tile lies in the cage `[-m, 2m) × [-m, 2m)`.  (FREEZE NOTE: Reading C stated only
`p 1 < 2m`; the proof consumes the full cage, which both repaired hypotheses supply, see
`notes/THM12-FREEZE-613.md`.)
T: every producible terminal source assembly occupies target block (N+1,10). -/
structure ShapeFacts
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (N : ℕ) (m : ℕ+) : Prop where
  zone : ∀ a : S.State, S.Producible a →
    a.1.support ⊆ simulationZone m N
  seedCage : ∀ p ∈ S.seed.support,
    -(m : ℤ) ≤ p 0 ∧ p 0 < 2 * (m : ℤ) ∧ -(m : ℤ) ≤ p 1 ∧ p 1 < 2 * (m : ℤ)
  terminalTop : ∀ a : S.State, S.Producible a → S.Terminal a →
    (extract m a.1 (![((N : ℤ) + 1), 10] : Pos)).support.Nonempty

end MW17
end

/- Original source header (imports hoisted):
import Definitions.Def_Tile_ATAM_Replay_r3
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
-/
/- Literal selected source commands: Tile.ATAM.Paths.Typed -/
section
namespace Tile

namespace ATAM

namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*}

/-- A typed node: a lattice position and an actual tile type. -/
abbrev Node (d : ℕ) (PortState : Type*) := Position d × TileType d PortState

/-- A finite typed word.  It may be empty. -/
abbrev TypedWord (d : ℕ) (PortState : Type*) := List (Node d PortState)

end Paths

end ATAM

end Tile
end

/- Original source header (imports hoisted):
import Tile.ATAM.Paths.Anchored
import Definitions.Def_Tile_ATAM_Transitivity_r3
-/
/- Literal selected source commands: Tile.ATAM.Paths.Compatible -/
section
namespace Tile

namespace ATAM

namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*}

namespace TypedWord

/-- The partial assembly of a word: the first node at a position wins.  On a
position-simple word every node is read back exactly (`asm_of_mem`). -/
def asm (w : TypedWord d PortState) : Configuration (Position d) (TileType d PortState) :=
  w.foldr (fun n c => Configuration.place c n.1 n.2) Configuration.empty

end TypedWord

end Paths

end ATAM

end Tile
end

/- Original source header (imports hoisted):
import Definitions.Def_MW17_defs
import Tile.ATAM.Paths.Compatible
-/
/- Literal selected source commands: Lemmas.Profile -/
section
namespace MW17.Profile

open Tile Tile.ATAM Tile.ATAM.Paths MW17

variable {Label : Type*} [DecidableEq Label]

/-- `ε` as `±1`. -/
def sign : Side → ℤ
  | .plus => 1
  | .minus => -1

/-- Doubled abscissa of `λ^ε_s = l + ε (s - 1)`. -/
def lam2 (x2 : ℤ) (e : Side) (s : ℕ) : ℤ := x2 + 2 * sign e * ((s : ℤ) - 1)

open Classical in
/-- `ε(P)`: the direction of `P`'s lowest glue on `l`; `plus` if `P` has no glue on `l`. -/
noncomputable def eps (x2 : ℤ) (P : List (PTile Label)) : Side :=
  if ∃ i, VisibleGlueOn P x2 i ∧ OutputDir P i west then .minus else .plus

open Classical in
/-- Doubled height of `P`'s lowest glue on the line of doubled abscissa `x2`; `⊤` if none. -/
noncomputable def yOn (P : List (PTile Label)) (x2 : ℤ) : WithTop ℤ :=
  if h : ∃ i, VisibleGlueOn P x2 i then ((mid2 P h.choose 1 : ℤ) : WithTop ℤ) else ⊤

/-- `y_s(P)`. -/
noncomputable def y (x2 : ℤ) (P : List (PTile Label)) (s : ℕ) : WithTop ℤ :=
  yOn P (lam2 x2 (eps x2 P) s)

end MW17.Profile
end

/- Original source header (imports hoisted):
import Definitions.Def_MW17_defs
-/
/- Literal selected source commands: Lemmas.Record -/
section
namespace MW17

open Tile Tile.ATAM

variable {Label : Type*} [DecidableEq Label]

/-- no unit horizontal grid edge with an endpoint in the seed has doubled midpoint abscissa x2 -/
def SeedClearOf (S : System 2 Label) (x2 : ℤ) : Prop :=
  ∀ q, S.seed q ≠ none → 2 * q 0 + 1 ≠ x2 ∧ 2 * q 0 - 1 ≠ x2

structure Record (S : System 2 Label) (m : ℕ+) (P : List (PTile Label)) where
  s : Side
  k : ℕ
  D : List (PTile Label)
  vis   : VisibleOnEllIn S m P s
  encl  : EnclosingBranch S m P k D
  low   : NowhereHSuccessful m (P.take (k + 1) ++ D.dropLast)
  same  : SameVisibleGlueOnEll S m (P.take (k + 1) ++ D.dropLast) P
  turn  : ∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
            HSuccessful S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) →
            TurnsFrom S s (P.take (k + 1) ++ D.take (a + 1) ++ Rp) (P.take (k + 1) ++ D) →
            ¬ Visible (P.take (k + 1) ++ D.take (a + 1) ++ Rp) k ∨
              LowerVisibleGlueOnEll S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) P
  cut   : VSide P s k ∧
            (match s with | .plus => ell2 S m < mid2 P k 0 | .minus => mid2 P k 0 < ell2 S m)
  full  : Visible (P.take (k + 1) ++ D) k
  clear : ∀ x2 : ℤ, (match s with
            | .plus  => ell2 S m ≤ x2 ∧ x2 ≤ mid2 P k 0
            | .minus => mid2 P k 0 ≤ x2 ∧ x2 ≤ ell2 S m) → SeedClearOf S x2

end MW17
end

/- Original source header (imports hoisted):
import Definitions.Def_Tile_Geometry_Grid_r3
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
-/
/- Literal selected source commands: Tile.Geometry.Planar.Lattice -/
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

/- Original source header (imports hoisted):
import Tile.Geometry.Planar.Lattice
import Tile.Geometry.WalkConstancy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
-/
/- Literal selected source commands: Tile.Geometry.Planar.CycleParity -/
section
namespace Tile

namespace Geometry

namespace Planar

open Finset

/-- A dual cell `(a, b)`: the unit square with centre `(a + 1/2, b + 1/2)`. -/
abbrev Cell := ℤ × ℤ

/-- The step `p → q` crosses the downward ray from the centre of the dual cell `c`. -/
def RayCross (c : Cell) (p q : Point) : Prop :=
  p.2 = q.2 ∧ p.2 ≤ c.2 ∧ ((p.1 = c.1 ∧ q.1 = c.1 + 1) ∨ (p.1 = c.1 + 1 ∧ q.1 = c.1))

instance (c : Cell) (p q : Point) : Decidable (RayCross c p q) := by
  unfold RayCross; infer_instance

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

/-- Crossings, with multiplicity, of the downward ray from the centre of `c`. -/
def crossingCount (c : Cell) : ℕ :=
  #{i ∈ range w.length | RayCross c (w.vertex i) (w.vertex (i + 1))}

/-- The GEO1 dual-cell parity `π(c)`. -/
def parity (c : Cell) : ZMod 2 := (w.crossingCount c : ZMod 2)

/-- Parity attached to a lattice point: that of the dual cell to its upper right. -/
def vertexParity (p : Point) : ZMod 2 := w.parity p

end ClosedWalk

end Planar

end Geometry

end Tile
end

/- Original source header (imports hoisted):
import Lemmas.SKey
-/
/- Literal selected source commands: Lemmas.SStmt -/
section
namespace MW17.LemmaS

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry MW17 MW17.Profile

variable {Label : Type*} [DecidableEq Label]

/-- The record prefix `E = P[0..k] D_{0..|D|-2}`. -/
def Epre {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} (R : Record S m P) :
    List (PTile Label) :=
  P.take (R.k + 1) ++ R.D.dropLast

end MW17.LemmaS
end

/- Original source header (imports hoisted):
import Tile.Geometry.Planar.CycleParity
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.Range
-/
/- Literal selected source commands: Tile.Geometry.LatticePath -/
section
namespace Tile

namespace Geometry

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

end LatticePath

end Geometry

end Tile
end

/- Original source header (imports hoisted):
import Definitions.Def_Tile_Geometry_Grid_r3
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
-/
/- Literal selected source commands: Tile.Geometry.Planar.Turn -/
section
namespace Tile

namespace Geometry

namespace Planar

/-- `-y`. -/
def south : Direction 2 := ⟨1, .negative⟩

end Planar

end Geometry

end Tile
end

/- Original source header (imports hoisted):
import Tile.Geometry.Planar.Turn
import Tile.Geometry.LatticePath
-/
/- Literal selected source commands: Tile.Geometry.Planar.Visibility -/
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

/-- The bonds of a lattice path as an obstacle set (MW17's path-only visibility). -/
def pathObstacles (P : LatticePath 2) : Set Segment := {s | s ∈ P.bonds}

end Planar

end Geometry

end Tile
end

/- Original source header (imports hoisted):
import Tile.Geometry.Planar.Visibility
-/
/- Literal selected source commands: Tile.Geometry.Planar.Polygon -/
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

theorem f2_zero : D.f2 0 = (4 * D.xm, 4 * D.ya) := by
  rw [f2, walkPt_of_mod (by norm_num)]; rfl

theorem f2_end : D.f2 (4 * (D.j - D.a)) = (4 * D.xj, 4 * D.yj) := by
  rw [f2, walkPt_of_mod (by omega), show D.a + 4 * (D.j - D.a) / 4 = D.j by
    have := D.a_lt; omega]
  rfl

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

/-- The microgrid walk of the canonical suffix `q[j+1..]`. -/
def tailPt (N : ℕ) : Point := walkPt D.q (D.j + 1) N

end PumpPolygonData

end Planar

end Geometry

end Tile
end

/- Original source header (imports hoisted):
import Tile.Geometry.Planar.Polygon
-/
/- Literal selected source commands: Tile.MW17.PumpVisibility -/
section
namespace Tile

namespace MW17

open Geometry Geometry.Planar

/-- The bonds of the pump prefix `q[0..K]`, as an obstacle set. -/
def pumpObstacles (q : ℕ → Position 2) (K : ℕ) : Set Segment :=
  {s | ∃ v, v + 1 ≤ K ∧ s = (q v, q (v + 1))}

end MW17

end Tile
end

/- Original source header (imports hoisted):
import Tile.MW17.Successful
import Tile.MW17.PumpVisibility
import Tile.ATAM.Paths.Pump
-/
/- Literal selected source commands: Tile.MW17.Visibility -/
section
namespace Tile

open Geometry Geometry.Planar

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

end MW17

end Tile
end

/- Original source header (imports hoisted):
import Lemmas.ShapeFacts
import lemmas.RepKey
import lemmas.Z3Zone
import lemmas.WholeSeedCage
import Mathlib.Combinatorics.Pigeonhole
import Lemmas.Record
-/
/- Literal selected source commands: lemmas.RepLemma58 -/
section
namespace MW17

/-- The glue with index `u` lies on one of the first `|S|(3m+1)+1` columns beyond `ℓ` on side `s`
(paper S17, L1). Abscissae are doubled. -/
def InWindow {Label : Type*} [DecidableEq Label] (S : Tile.ATAM.System 2 Label) (m : ℕ+) (P : List (PTile Label))
    (s : Side) (u : ℕ) : Prop :=
  match s with
  | .plus => ell2 S m < mid2 P u 0 ∧
      mid2 P u 0 ≤ ell2 S m + 2 * ((S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 1)
  | .minus => ell2 S m - 2 * ((S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 1) ≤ mid2 P u 0 ∧
      mid2 P u 0 < ell2 S m

end MW17
end

section
namespace MW17.P2MStage1Draft
open Tile Tile.ATAM Tile.Geometry Tile.Blocks MW17
universe u v
/-- Transparent exact expansion of the native zone field Z. -/
def ZoneField {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (N : ℕ) (m : ℕ+) : Prop :=
  ∀ a : S.State, S.Producible a → a.1.support ⊆ simulationZone m N

/-- Transparent exact expansion of the native original-seed cage field C. -/
def CageField {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (m : ℕ+) : Prop :=
  ∀ p ∈ S.seed.support,
    -(m : ℤ) ≤ p 0 ∧ p 0 < 2 * (m : ℤ) ∧
      -(m : ℤ) ≤ p 1 ∧ p 1 < 2 * (m : ℤ)

/-- Transparent exact expansion of the native terminal-top block field T. -/
def TerminalTopField {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (N : ℕ) (m : ℕ+) : Prop :=
  ∀ a : S.State, S.Producible a → S.Terminal a →
    (extract m a.1 (![((N : ℤ) + 1), 10] : Pos)).support.Nonempty

/-- Exact native Rep58 window, retaining both side-dependent inequalities. -/
def Window {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (m : ℕ+) (P : List (PTile Label))
    (s : Side) (k : ℕ) : Prop :=
  match s with
  | .plus => ell2 S m < mid2 P k 0 ∧
      mid2 P k 0 ≤ ell2 S m + 2 * ((S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 1)
  | .minus => ell2 S m - 2 * ((S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 1) ≤ mid2 P k 0 ∧
      mid2 P k 0 < ell2 S m

/-- Native SeedClearOf, with both doubled adjacent horizontal midpoints. -/
def SeedClear {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (x2 : ℤ) : Prop :=
  ∀ q, S.seed q ≠ none → 2 * q 0 + 1 ≠ x2 ∧ 2 * q 0 - 1 ≠ x2

/-- Exact eight proof fields of Record for its explicit three data fields s,k,D.
The turn reference and full-visible reference both retain the full branch D. -/
def RecordFields {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (m : ℕ+) (P : List (PTile Label))
    (s : Side) (k : ℕ) (D : List (PTile Label)) : Prop :=
  VisibleOnEllIn S m P s ∧
  EnclosingBranch S m P k D ∧
  NowhereHSuccessful m (P.take (k + 1) ++ D.dropLast) ∧
  SameVisibleGlueOnEll S m (P.take (k + 1) ++ D.dropLast) P ∧
  (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
    HSuccessful S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) →
    TurnsFrom S s (P.take (k + 1) ++ D.take (a + 1) ++ Rp)
      (P.take (k + 1) ++ D) →
    ¬ Visible (P.take (k + 1) ++ D.take (a + 1) ++ Rp) k ∨
      LowerVisibleGlueOnEll S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) P) ∧
  (VSide P s k ∧
    (match s with | .plus => ell2 S m < mid2 P k 0
                  | .minus => mid2 P k 0 < ell2 S m)) ∧
  Visible (P.take (k + 1) ++ D) k ∧
  (∀ x2 : ℤ, (match s with
    | .plus => ell2 S m ≤ x2 ∧ x2 ≤ mid2 P k 0
    | .minus => mid2 P k 0 ≤ x2 ∧ x2 ≤ ell2 S m) → SeedClear S x2)


end MW17.P2MStage1Draft
end


