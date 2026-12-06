-- Prove2me | solution 1 for MW17.stage2_fullvis
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-13T13:20:59.259464+00:00
-- url     : https://prove2.me/submissions/d13af772-53af-4ef8-a22a-5d7f43560adf

import Theorems.hex_06.hex_96.Thm_MW17_stage2_geometry15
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
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.Range
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Int.Interval
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Definitions.hex_5c.hex_17.Def_Tile_ATAM_FiniteRun_r3
import Definitions.hex_d7.hex_6e.Def_Tile_ATAM_Ancestry_r3
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic
import Mathlib.Data.Finset.Max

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

section
open Tile Tile.ATAM Tile.Geometry Tile.Geometry.Planar Tile.Blocks MW17
noncomputable def Tile.Geometry.LatticePath.bond_vertexAt [hGeometry : Fact MW17.P2MStage1Draft.node_geometry15] :
  (∀ {d : ℕ} (P : LatticePath d) {s : ℕ}, s + 1 < P.vertices.length →
    (P.vertexAt s, P.vertexAt (s + 1)) ∈ P.bonds) := by
  exact (hGeometry.out : MW17.P2MStage1Draft.node_geometry15).2.1

noncomputable def Tile.Geometry.LatticePath.vertexAt_inj [hGeometry : Fact MW17.P2MStage1Draft.node_geometry15] :
  (∀ {d : ℕ} (P : LatticePath d) {s t : ℕ},
    s < P.vertices.length → t < P.vertices.length →
    P.vertexAt s = P.vertexAt t → s = t) := by
  exact (hGeometry.out : MW17.P2MStage1Draft.node_geometry15).2.2.2.1

noncomputable def Tile.Geometry.Planar.PumpPolygonData.first_crossing [hGeometry : Fact MW17.P2MStage1Draft.node_geometry15] :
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
        ¬D.polygon.Visits (D.tailPt M) ∧ D.polygon.vertexParity (D.tailPt M) = 0) := by
  exact (hGeometry.out : MW17.P2MStage1Draft.node_geometry15).2.2.2.2.2.1

noncomputable def Tile.Geometry.Planar.PumpPolygonData.q_adj [hGeometry : Fact MW17.P2MStage1Draft.node_geometry15] :
  (∀ (D : PumpPolygonData) (w : ℕ), Adjacent (D.q w) (D.q (w + 1))) := by
  exact (hGeometry.out : MW17.P2MStage1Draft.node_geometry15).2.2.2.2.2.2.1

noncomputable def Tile.Geometry.Planar.PumpPolygonData.ray_parity [hGeometry : Fact MW17.P2MStage1Draft.node_geometry15] :
  (∀ (D : PumpPolygonData) {t : ℕ}, t < D.j →
    ((D.P.vertexAt (t + 1)) 0 = (D.P.vertexAt t) 0 + 1 ∧
      (D.P.vertexAt (t + 1)) 1 = (D.P.vertexAt t) 1) →
    VisibleFrom (pathObstacles D.P) Tile.Geometry.Planar.south
      (D.P.vertexAt t) (D.P.vertexAt (t + 1)) →
    (D.P.vertexAt t) 0 < D.xj → ∀ {h : ℤ}, 4 * D.Y < h →
    h < 4 * (D.P.vertexAt t) 1 →
    D.polygon.vertexParity (4 * (D.P.vertexAt t) 0 + 2, h) = 1) := by
  exact (hGeometry.out : MW17.P2MStage1Draft.node_geometry15).2.2.2.2.2.2.2.1

noncomputable def Tile.Geometry.Planar.PumpPolygonData.tailPt_mid [hGeometry : Fact MW17.P2MStage1Draft.node_geometry15] :
  (∀ (D : PumpPolygonData) {k : ℕ}, D.j + 1 ≤ k → ∀ {c r : ℤ},
    HorizontalAt (D.q k, D.q (k + 1)) c r →
    D.tailPt (4 * (k - (D.j + 1)) + 2) = (4 * c + 2, 4 * r)) := by
  exact (hGeometry.out : MW17.P2MStage1Draft.node_geometry15).2.2.2.2.2.2.2.2.1

noncomputable def Tile.Geometry.Planar.exists_baseline [hGeometry : Fact MW17.P2MStage1Draft.node_geometry15] :
  (∀ (q : ℕ → Position 2) (K : ℕ), ∃ Y : ℤ, ∀ w ≤ K, Y + 2 ≤ (q w) 1) := by
  exact (hGeometry.out : MW17.P2MStage1Draft.node_geometry15).2.2.2.2.2.2.2.2.2.1

noncomputable def Tile.Geometry.Planar.exists_globalMin [hGeometry : Fact MW17.P2MStage1Draft.node_geometry15] :
  (∀ (P : LatticePath 2) (j : ℕ),
    ∃ a ≤ j, ∀ s ≤ j, (P.vertexAt a) 0 ≤ (P.vertexAt s) 0) := by
  exact (hGeometry.out : MW17.P2MStage1Draft.node_geometry15).2.2.2.2.2.2.2.2.2.2.1

noncomputable def Tile.MW17.SignedAt.horizontalAt [hGeometry : Fact MW17.P2MStage1Draft.node_geometry15] :
  (∀ {P : LatticePath 2} {e : AxisSign} {s : ℕ}, Tile.MW17.SignedAt P e s →
    HorizontalAt (P.vertexAt s, P.vertexAt (s + 1))
      (Tile.MW17.bondColumn P e s) ((P.vertexAt s) 1)) := by
  exact (hGeometry.out : MW17.P2MStage1Draft.node_geometry15).2.2.2.2.2.2.2.2.2.2.2.1

noncomputable def Tile.MW17.pump_adj [hGeometry : Fact MW17.P2MStage1Draft.node_geometry15] :
  (∀ (P : LatticePath 2) {i j : ℕ}, i < j → ∀ {q : ℕ → Position 2},
    (∀ w ≤ j, q w = P.vertexAt w) →
    (∀ w, i ≤ w → q (w + (j - i)) =
      Position.translate (P.vertexAt j - P.vertexAt i) (q w)) →
    j < P.vertices.length → ∀ w : ℕ, Adjacent (q w) (q (w + 1))) := by
  exact (hGeometry.out : MW17.P2MStage1Draft.node_geometry15).2.2.2.2.2.2.2.2.2.2.2.2.1

noncomputable def Tile.MW17.pump_join_visible_pos [hGeometry : Fact MW17.P2MStage1Draft.node_geometry15] :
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
        (P.vertexAt j) (P.vertexAt (j + 1))) := by
  exact (hGeometry.out : MW17.P2MStage1Draft.node_geometry15).2.2.2.2.2.2.2.2.2.2.2.2.2.1

noncomputable def Tile.MW17.pump_keeps_visible_signed [hGeometry : Fact MW17.P2MStage1Draft.node_geometry15] :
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
      (P.vertexAt t) (P.vertexAt (t + 1))) := by
  exact (hGeometry.out : MW17.P2MStage1Draft.node_geometry15).2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

section
variable [geometry15Fact : Fact MW17.P2MStage1Draft.node_geometry15]
include geometry15Fact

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



/-- The doubled-lattice point of the midpoint of the lattice edge `p q`. -/
def midP (p q : MW17.Pos) : Point := (p 0 + q 0, p 1 + q 1)











/-! ## Translation of closed walks -/















/-! ## Multiplicities at a vertex of a simple cycle -/









/-! ## (LS), (LS-half) -/





/-! ## Off-curve points and edges -/







/-! ## (G) -/





/-! ## (SR) -/







/-! ## (LP) -/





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

























/-! ### Non-vacuity -/







end Planar
end Geometry
end Tile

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



/-! ### VIS0: the MW17 instance on a simple path -/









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



































/-! ### Non-vacuity -/







end Planar
end Geometry
end Tile

end

/- Original source header (imports hoisted; attribution retained):
import Lemmas.Record
import Tile.MW17.Visibility
-/
/- Source Lemmas.F11Pump; source SHA256 a37ee7196a6394bbfd3c49603cb7d115c9c08133fb61dc75e7c84a9a808f3a10 -/
section
set_option autoImplicit false


/-!
# F11/F12 base: the pumping of a list path (MW17 Definition 2.4; ANSWER-d8 §9.6.2, D2)

For a list path `P` and `i < j`, with `Δ = pos P_j - pos P_i` and `d = j - i`, the pumping `q` is
the infinite word with `q_t = P_t` for `t ≤ j` and `q_{t+d} = q_t + Δ` for `t > i`.  It is written
in closed form: for `t > i`, `q_t = P_{i+1+(t-i-1)%d} + ((t-i-1)/d) Δ`.
-/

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

/- Original source header (imports hoisted; attribution retained):
import Lemmas.F11Pump
-/
/- Source Lemmas.F11Vis; source SHA256 e22be7d99e35a125c9af7bb41c7e725e3dafff6e225816d3832ed4b59361a652 -/
section
set_option autoImplicit false


/-!
# F11: list-word visibility under pumping

This file adapts the compiled positional VIS theorems for
`LatticePath 2` to the frozen list vocabulary and `MW17.Pump.pumpW`.
-/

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
  listLatticePath S P h.path (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))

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
  simpa [ps] using (geom_vertexAt h (u := v) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))).symm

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
    rw [geom_vertexAt h (u := j) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)), geom_vertexAt h (u := i) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))]
    funext k
    simp [delta, Position.translate, add_comm]
  · have hiv : i < v := by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)
    rw [pumpW_period P h.hij hiv]
    rw [geom_vertexAt h (u := j) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)), geom_vertexAt h (u := i) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))]
    funext k
    simp [trT, delta, Position.translate, add_comm]

/-- Simplicity on `0,...,n-1`, in the inclusive convention of the positional theorem. -/
private theorem q_simple {S : System 2 Label} {P : List (PTile Label)}
    {s : Side} {i j n : ℕ} (h : PumpPrefix S P s i j n) :
    ∀ u ≤ n - 1, ∀ v ≤ n - 1,
      (pumpW P i j u).1 = (pumpW P i j v).1 → u = v := by
  intro u hu v hv huv
  exact h.simple u v (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)) huv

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
  rw [geom_vertexAt h (u := t) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)), geom_vertexAt h (u := t + 1) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))]
  cases s with
  | plus =>
      constructor
      · have hx := congrFun hdir.2 0
        simp [axisSign, MW17.Side.dir, MW17.east, Direction.step,
          Position.translate, AxisSign.coefficient, Pi.single_apply] at hx ⊢
        first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)
      · have hy := congrFun hdir.2 1
        simp [axisSign, MW17.Side.dir, MW17.east, Direction.step,
          Position.translate, AxisSign.coefficient, Pi.single_apply] at hy ⊢
        first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)
  | minus =>
      constructor
      · have hx := congrFun hdir.2 0
        simp [axisSign, MW17.Side.dir, MW17.west, Direction.step,
          Position.translate, AxisSign.coefficient, Pi.single_apply] at hx ⊢
        first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)
      · have hy := congrFun hdir.2 1
        simp [axisSign, MW17.Side.dir, MW17.west, Direction.step,
          Position.translate, AxisSign.coefficient, Pi.single_apply] at hy ⊢
        first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)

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
    first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)
  · exfalso
    first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)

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
    first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)
  apply hv.2.2 u huP hut
  have hm_u := horizontalAt_midpoint_sums hhor
  have hm_t := horizontalAt_midpoint_sums htarget
  have eu := geom_vertexAt h (u := u) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))
  have eu1 := geom_vertexAt h (u := u + 1) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))
  have et := geom_vertexAt h (u := t) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))
  have et1 := geom_vertexAt h (u := t + 1) hv.1
  constructor
  · unfold mid2
    rw [← eu, ← eu1, ← et, ← et1]
    simp only [Pi.add_apply]
    first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)
  · unfold mid2
    rw [← eu, ← eu1, ← et, ← et1]
    simp only [Pi.add_apply]
    first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)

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
  · rw [ps_pumpL P (i := i) (j := j) (n := n) (t := t) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)),
      ps_pumpL P (i := i) (j := j) (n := n) (t := t + 1) htn,
      hqt, hqt1]
    exact hsign.2
  · intro u hu hut
    rintro ⟨hmx, hmy⟩
    have huN : u + 1 < n := by
      simpa [HasGlue, pumpL_length] using hu
    unfold mid2 at hmx hmy
    rw [ps_pumpL P (i := i) (j := j) (n := n) (t := u) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)),
      ps_pumpL P (i := i) (j := j) (n := n) (t := u + 1) huN,
      ps_pumpL P (i := i) (j := j) (n := n) (t := t) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)),
      ps_pumpL P (i := i) (j := j) (n := n) (t := t + 1) htn,
      hqt, hqt1] at hmx hmy
    simp only [Pi.add_apply] at hmx hmy
    have hadj := q_adj (h := h) (u := u)
    obtain ⟨r, hhor⟩ :=
      horizontalAt_of_adjacent_same_midX htarget hadj hmx
    have hm_u := horizontalAt_midpoint_sums hhor
    have hm_t := horizontalAt_midpoint_sums htarget
    have hrle : r ≤ (geom h).vertexAt t 1 := by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)
    rcases lt_or_eq_of_le hrle with hr | hr
    · obtain ⟨x, hx, hseg⟩ :=
        (southRay_hits_iff htarget hadj).mpr ⟨r, hr, hhor⟩
      exact hopen ((pumpW P i j u).1, (pumpW P i j (u + 1)).1)
        ⟨u, by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega), rfl⟩ x hx hseg
    · subst r
      rcases horizontalAt_same_edge hhor htarget with heq | heq
      · simp only [Prod.mk.injEq] at heq
        have hut' : u = t := h.simple u t (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))
          (heq.1.trans hqt.symm)
        exact hut hut'
      · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
        have h1 : u = t + 1 := h.simple u (t + 1) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)) htn
          (heq.1.trans hqt1.symm)
        have h2 : u + 1 = t := h.simple (u + 1) t huN (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))
          (heq.2.trans hqt.symm)
        first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)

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
    rw [geom_vertexAt h (u := j) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)), geom_vertexAt h (u := i) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))]
    exact side_sub_pos h.ord
  have hxt : (axisSign s).coefficient * (geom h).vertexAt t 0 <
      (axisSign s).coefficient * (geom h).vertexAt j 0 := by
    rw [geom_vertexAt h (u := t) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)), geom_vertexAt h (u := j) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))]
    exact side_mul_lt hcol
  exact Tile.MW17.pump_keeps_visible_signed (geom h) (axisSign s) h.hij
    (by simpa using h.hj) hsi hsj hvi hvj hdx
    (fun u => (pumpW P i j u).1) (q_prefix h) (q_period h)
    (K := n - 1) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)) (q_simple h) ht hst hvt' hxt

/-- (VIS), part (a): an earlier glue pointing the same way, visible in `P` and strictly
inward of glue `j`. -/
theorem visible_inner {S : System 2 Label} {P : List (PTile Label)} {s : Side}
    {i j n : ℕ} (h : PumpPrefix S P s i j n) {t : ℕ} (ht : t < j)
    (hvt : VSide P s t) (hcol : Side.lt s (ps P t 0) (ps P j 0)) :
    Visible (pumpL P i j n) t := by
  have hopen := visible_inner_open h ht hvt hcol
  exact visible_of_open h (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)) (signedAt h hvt.2)
    (q_prefix h t (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))) (q_prefix h (t + 1) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))) hopen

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
    (K := n - 1) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)) hopeni
  rcases hjoin with ⟨hqj, hqj1, _, hopenj⟩
  exact visible_of_open h (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)) hsj hqj hqj1 hopenj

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
    rw [geom_vertexAt h (u := v) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)),
      geom_vertexAt h (u := v + 1) hv.1] at hy
    exact hy
  · intro u hu huv
    rintro ⟨hmx, hmyle⟩
    have hnotlt := hv.2.2 u hu huv (hmx.trans hv.2.1)
    have hlenu : u + 1 < P.length := hu
    have hmyeq : mid2 P u 1 = mid2 P v 1 := by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)
    have eu := geom_vertexAt h (u := u) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))
    have eu1 := geom_vertexAt h (u := u + 1) hu
    have ev := geom_vertexAt h (u := v) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))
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
    have hre : r = (geom h).vertexAt v 1 := by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)
    subst r
    rcases horizontalAt_same_edge hhor htarget with heq | heq
    · simp only [Prod.mk.injEq] at heq
      have hu0 : u < (geom h).vertices.length := by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)
      have hv0 : v < (geom h).vertices.length := by simpa using Nat.lt_of_succ_lt hv.1
      exact huv ((geom h).vertexAt_inj hu0 hv0 heq.1)
    · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
      have hu0 : u < (geom h).vertices.length := by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)
      have hu1 : u + 1 < (geom h).vertices.length := by simpa using hu
      have hv0 : v < (geom h).vertices.length := by simpa using Nat.lt_of_succ_lt hv.1
      have hv1 : v + 1 < (geom h).vertices.length := by simpa using hv.1
      have h1 := (geom h).vertexAt_inj hu0 hv1 heq.1
      have h2 := (geom h).vertexAt_inj hu1 hv0 heq.2
      first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)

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
    rw [ps_pumpL P (i := i) (j := j) (n := n) (t := v) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)),
      ps_pumpL P (i := i) (j := j) (n := n) (t := v + 1) (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)),
      pumpW_of_le P h.hij (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega)), pumpW_of_le P h.hij (by first | omega | (have _h1 := h.hij; have _h2 := h.hj; have _h3 := h.hn; omega))]
    simp only [Pi.add_apply]
    simpa [ps] using hvx
  refine ⟨hvis.1, hmidv, ?_⟩
  intro u hu huv hux
  intro hlow
  apply hvis.2.2 u hu huv
  exact ⟨hux.trans hmidv.symm, le_of_lt hlow⟩

end MW17.VIS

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
import Lemmas.F11Pump
import Lemmas.F9PUFinite
-/
/- Source Lemmas.F12Stop; source SHA256 36717ebe4a86de81874950166941fc2e19eec285db44a4dfc92a7643e4b9c411 -/
section
set_option autoImplicit false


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

/- Original source header (imports hoisted; attribution retained):
import Lemmas.F12Stop
-/
/- Source Lemmas.F12LeafP4; source SHA256 230bc1aa8a3566ea9a1cf77c12c617fdc62902bb032a0cec385c89417349dd82 -/
section
set_option autoImplicit false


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

/- Original source header (imports hoisted; attribution retained):
import Definitions.Def_MW17_defs
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic
-/
/- Source Lemmas.F12Turns; source SHA256 07c5310f3d66062a27dce27ef8320976f9babda10efdff7d253c5903369e74ff -/
section
set_option autoImplicit false


/-!
# F12: composition of turns and a latest member

Status: UNCOMPILED (Lean 4.30.0 / Mathlib c5ea00351c28e24afc9f0f84379aa41082b1188f).
No additional hypotheses are imposed on the requested statements.
-/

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

/- Original source header (imports hoisted; attribution retained):
import Lemmas.F12Turns
import Lemmas.F12Stop
-/
/- Source Lemmas.F12LeafP8; source SHA256 c88dc9f8d6c1d514593a78eb350ef0bcdbe9e6be2320b130b7a278a08dc12313 -/
section
set_option autoImplicit false


/-!
# F12 leaf P8a: the backward-translated branch

Status: UNCOMPILED (Lean 4.30.0 / Mathlib c5ea00351c28e24afc9f0f84379aa41082b1188f).
The file contains no `sorry`, `admit`, axiom, unsafe definition or partial definition.
-/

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

/- Original source header (imports hoisted; attribution retained):
import Lemmas.F12Turns
import Lemmas.F12Stop
import Mathlib.Data.Finset.Max
-/
/- Source Lemmas.F12LeafP9; source SHA256 2eed5b0766e14757e06218b54106dd0a4c6ed46d637faaacd3681e73f21c229f -/
section
set_option autoImplicit false


/-!
# P9: the forward branch

UNCOMPILED: Lean 4.30.0 / Mathlib c5ea00351c28e24afc9f0f84379aa41082b1188f.

This file contains complete proof scripts for full_visible and leaf
with their requested hypotheses.
The requested theorem forward_departs is omitted: its remaining planar
path-simplicity obligation is described after the file.
-/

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

/- Original source header (imports hoisted; attribution retained):
import Lemmas.F12Stop
import Lemmas.F9PUFinite
-/
/- Source Lemmas.F12StopB; source SHA256 1ec6f4d79607b8e5d82033d64917ff45e531fcd1c34ba5b5a1043e0936f10e63 -/
section
set_option autoImplicit false


/-!
UNCOMPILED proof draft for MW17 P1--P3.

This module deliberately imports the three compiled support theorems from
`Lemmas.F12Stop` and does not restate them.
-/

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

/- Original source header (imports hoisted; attribution retained):
import Lemmas.ShapeFacts
import Lemmas.F12StopB
import Lemmas.F12LeafP4
import Lemmas.F12LeafP8
import Lemmas.F12LeafP9
import Lemmas.F11Vis
import Lemmas.F9PUFinite
import lemmas.Z3Zone
import Lemmas.CurveKit
-/
/- Source Lemmas.F12Search; source SHA256 8dcacc9929b1f877e1e8076b01135af8fd308d1d167911b8318073d85a7846d4 -/
section
set_option autoImplicit false


/-!
# F12: the P1--P9 search driver

This file contains only the search/selection layer.  The three branch leaves and their
endpoint-aware turn clauses are supplied by `F12LeafP4`, `F12LeafP8`, and `F12LeafP9`.
The two finite prefix searches below use the *least failing length*.  This is equivalent
to the paper's largest admissible prefix because the proof uses only the retained prefix
and its first excluded tile; it also avoids any dependency on a particular finite-max API.
-/

namespace MW17

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry Tile.Blocks
open MW17.Pump MW17.PumpStop MW17.Turns
open MW17.Curve MW17.Planar

variable {Label : Type*} [DecidableEq Label]

private abbrev Outside (S : System 2 Label) (m : ℕ+) (N : ℕ) : Prop :=
  ∃ Q : List (PTile Label), GrowsFrom S S.seedState Q ∧
    ∃ a ∈ Q, a.1 ∉ simulationZone m N

/-! ## Elementary accessors -/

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



/-! ## Prefix closure -/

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

/-! ## Adding one prescribed tile -/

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

/-! ## Zone arithmetic and source tiles -/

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

private theorem zone_of_growing_mem.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {W : List (PTile Label)} (hW : GrowsFrom S S.seedState W)
    {a : PTile Label} (ha : a ∈ W) : a.1 ∈ simulationZone m N := by
  obtain ⟨β, hβ, hplaced⟩ :=
    GrowsProduced.growsFrom_seed_producible S htemp hW
  apply hEP.zone_mem β hβ
  show β.1 a.1 ≠ none
  rw [hplaced a ha]
  exact Option.some_ne_none _

private theorem translate_outside.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {W : List (PTile Label)} (hW : GrowsFrom S S.seedState W)
    {a : PTile Label} (ha : a ∈ W) (w : Pos)
    (hsrc : 2 * (m : ℤ) ≤ a.1 1)
    (hdst : 2 * (m : ℤ) ≤ (a.1 + w) 1)
    (hw : 3 * (m : ℤ) ≤ |w 0|) :
    (trT w a).1 ∉ simulationZone m N := by
  change a.1 + w ∉ simulationZone m N
  exact zone_shift_out m N a.1 w
    (zone_of_growing_mem S htemp N hN m hEP hW ha) hsrc hdst hw

/-! ## Pair/order facts and the P4 data -/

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

/-! ## The backward search -/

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

private theorem back_high_outside.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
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
    have hout := translate_outside S htemp N hN m hEP hA.1
      hsrcMem (ps P i - ps P j) hsrcY hdstY hdx'
    rw [hat]
    exact hout

private theorem back_full_outside.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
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
  have hout := translate_outside S htemp N hN m hEP hA.1
    hsrcMem (ps P i - ps P j) hsrc2 hdst2 hdx'
  rw [htb]
  exact hout

/-! ## Refactoring a nonempty P8 family member at its actual turn -/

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

/-! ## The forward search -/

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

private theorem forward_high_outside.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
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
    exact translate_outside S htemp N hN m hEP hU.1 hcU
      (ps P j - ps P i) hsrcY hdstY hdx

private theorem forward_full_outside.{v} {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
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
  exact translate_outside S htemp N hN m hEP hU.1 hcU
    (ps P j - ps P i) hsrcY hdstY hdx

/-! ## Main driver -/

/-- **Repaired Lemma 5.10, including FULL-VIS.** -/
theorem lemma_5_10_fullvis.{v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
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
    · have hfinPU := F9.pu_finite_instance S htemp N hN m hEP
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
        have hout := back_full_outside S htemp N hN m hEP hA hij hagreeA
          (by rw [← hword]; exact hbackFull.1)
        exact Or.inl hout
      · obtain ⟨L, hL1, hL, hgoodL, hbadL⟩ :=
          choose_back_cut hgood0 hgood1 hbackFull
        let W := P.take (i + 1) ++ (LeafP8.back P A i j).take L
        by_cases hhigh : ∃ a ∈ W, hHeight m ≤ a.1 1
        · exact Or.inl (back_high_outside S htemp N hN m hEP hbelow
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
            · have hout := forward_full_outside S htemp N hN m hEP hU hij
                hUeq ha hSx0 (by simpa using hfwdFull.1)
              exact Or.inl hout
            · obtain ⟨t, ht, hgoodT, hbadT⟩ :=
                choose_forward_cut hgoodF0 hfwdFull
              let V := P.take (j + 1) ++
                LeafP9.fwd P i j
                  ((LeafP9.di P A i j L).take (a + 1) ++ Sx.take t)
              by_cases hhighV : ∃ b ∈ V, hHeight m ≤ b.1 1
              · exact Or.inl (forward_high_outside S htemp N hN m hEP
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

end

open Tile Tile.ATAM Tile.Geometry Tile.Blocks MW17

theorem stage3_checked_body.{v} : MW17.P2MStage1Draft.node_geometry15 →
    MW17.P2MStage1Draft.node_fullvis.{v} := by
  intro hGeometry
  letI : Fact MW17.P2MStage1Draft.node_geometry15 := ⟨hGeometry⟩
  intro Label inst S htemp N hN m hZ hC hTop P hP s hvis i j hij
  exact MW17.lemma_5_10_fullvis S htemp N hN m ⟨hZ, hC, hTop⟩ P hP s hvis i j hij

theorem solution.{v} : MW17.P2MStage1Draft.node_fullvis.{v} :=
  stage3_checked_body.{v} (@MW17.stage2_geometry15)
