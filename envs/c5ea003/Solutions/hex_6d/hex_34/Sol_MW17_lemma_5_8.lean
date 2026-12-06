-- Prove2me | solution 1 for MW17.lemma_5_8
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-12T20:11:26.096887+00:00
-- url     : https://prove2.me/submissions/afc1079c-e79b-4310-af1b-f53c39d2ad28

import Definitions.hex_e1.hex_e8.Def_MW17_defs
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
import Definitions.hex_5c.hex_17.Def_Tile_ATAM_FiniteRun_r3
import Definitions.hex_d7.hex_6e.Def_Tile_ATAM_Ancestry_r3
import Definitions.hex_e4.hex_ed.Def_Tile_ATAM_Replay_r3
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Original source header (imports hoisted):
import Definitions.Def_MW17_defs
import Mathlib.Computability.TuringMachine.PostTuringMachine
-/
/- Source module: Definitions.Def_MW17_shape -/
section
set_option autoImplicit false


/-!
# MW17 Theorem 1.2: shape interface, bounded Turing machines, Section 7 reduction (definitions only)

Frozen (ASSIGN-613-10) from reading C (Q4484) section 5; statements of the theorems are in
`Thm_MW17_shape.lean` and `Thm_MW17_thm12.lean`.  Deviations from reading C are listed in
`notes/THM12-FREEZE-613.md`.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

abbrev TTy (Label : Type*) :=
  TileType 2 (GluePort Label)

abbrev Raw (Label : Type*) :=
  RawAssembly 2 (GluePort Label)

/-- MW17 Definition 2.1, source side: supports represented from producible
terminal source states. No target legality, target producibility, label equality,
or dynamics clause is included. -/
def RepresentedTerminalShapes
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N))) :
    Set (Set Pos) :=
  {D | ∃ a : S.State,
    S.Producible a ∧ S.Terminal a ∧
      (R.represented (SliceEmbedding.sameDimension 2) a.1).support = D}

/-- MW17 Definition 2.1, target side. -/
def TargetTerminalShapes (N : ℕ) : Set (Set Pos) :=
  {D | ∃ b : (FlippedL.system.{u} N).State,
    (FlippedL.system.{u} N).Producible b ∧
    (FlippedL.system.{u} N).Terminal b ∧ b.1.support = D}

/-- MW17 Definition 2.1: equality only of terminal supports. -/
def EquivalentTerminalShapes
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N))) : Prop :=
  RepresentedTerminalShapes S N m R = TargetTerminalShapes.{u} N

/-- The separate represented-seed support equality displayed in printed
Theorem 6.1. -/
def SeedShapeMatches
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N))) : Prop :=
  (R.represented (SliceEmbedding.sameDimension 2) S.seed).support =
    (FlippedL.seed.{u} N).support

/-- Reading A's sufficient no-erasure specialization. This is not general
representation validity and is stronger than the preferred main theorem. -/
def NonemptyDecodes
    {simulatorTile targetTile : Type*} {m : ℕ+}
    (R : Representation 2 2 m simulatorTile targetTile) : Prop :=
  ∀ c, c.support.Nonempty → ∃ t, R.decode c = some t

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

namespace BoundedTM

open Turing

/-- Blank plus the binary input alphabet. -/
inductive Symbol
  | blank
  | zero
  | one
  deriving DecidableEq

instance : Inhabited Symbol := ⟨.blank⟩

abbrev Input := List Bool

/-- Binary input encoded on the TM0 tape. -/
def encodeInput (x : Input) : List Symbol :=
  x.map fun b => if b then .one else .zero

/-- Finite-control deterministic one-tape machine based on Mathlib TM0.
`Supports` is the trusted finite-control condition; `accepting` labels are a
subset of the supported labels. -/
structure Machine (Q : Type*) [Inhabited Q] [DecidableEq Q] where
  transition : Turing.TM0.Machine Symbol Q
  states : Finset Q
  supports : Turing.TM0.Supports transition (↑states : Set Q)
  accepting : Finset Q
  accepting_subset : accepting ⊆ states

/-- TM0 configurations are head-relative, so an absolute head coordinate is
carried separately for a standard tape-space measure. -/
structure LocatedCfg (Q : Type*) [Inhabited Q] where
  core : Turing.TM0.Cfg Symbol Q
  head : ℤ

variable {Q : Type*} [Inhabited Q] [DecidableEq Q]

/-- Initial TM0 configuration with the first input symbol under the head. -/
def initial (x : Input) : LocatedCfg Q :=
  ⟨Turing.TM0.init (encodeInput x), 0⟩

/-- One TM0 step, instrumented only with the absolute head coordinate. -/
def Machine.step (M : Machine Q) (c : LocatedCfg Q) :
    Option (LocatedCfg Q) :=
  match M.transition c.core.q c.core.Tape.1 with
  | none => none
  | some (q', action) =>
      let tape' :=
        match action with
        | .move d => c.core.Tape.move d
        | .write a => c.core.Tape.write a
      let head' :=
        match action with
        | .move .left => c.head - 1
        | .move .right => c.head + 1
        | .write _ => c.head
      some ⟨⟨q', tape'⟩, head'⟩

/-- Exact bounded execution. It stutters at the first halted configuration. -/
def Machine.runFor (M : Machine Q) (x : Input) : ℕ → LocatedCfg Q
  | 0 => initial x
  | k + 1 =>
      match M.step (M.runFor x k) with
      | none => M.runFor x k
      | some c => c

/-- The configuration after `k` transitions is halted. Because `runFor` stutters,
this is also the usual “halted by time k” predicate. -/
def Machine.HaltedBy (M : Machine Q) (x : Input) (k : ℕ) : Prop :=
  M.step (M.runFor x k) = none

/-- Exact first halting time. -/
def Machine.FirstHaltsAt (M : Machine Q) (x : Input) (k : ℕ) : Prop :=
  M.HaltedBy x k ∧ ∀ j, j < k → ¬M.HaltedBy x j

/-- Acceptance means halting in a designated accepting control label. -/
def Machine.Accepts (M : Machine Q) (x : Input) : Prop :=
  ∃ k, M.HaltedBy x k ∧ (M.runFor x k).core.q ∈ M.accepting

/-- During the first `k` transitions, all visited head positions and all initial
input positions fit in one interval of at most `bound` tape cells. -/
def Machine.UsesSpaceThrough
    (M : Machine Q) (x : Input) (k bound : ℕ) : Prop :=
  ∃ lo hi : ℤ,
    lo ≤ hi ∧ hi - lo + 1 ≤ (bound : ℤ) ∧
    (∀ j, j ≤ k → lo ≤ (M.runFor x j).head ∧ (M.runFor x j).head ≤ hi) ∧
    (∀ i, i < x.length → lo ≤ (i : ℤ) ∧ (i : ℤ) ≤ hi)

/-- “Halts on every input within t(n) steps using s(n) cells.” Time and space
are upper bounds, as in standard complexity terminology. -/
def Machine.HaltsWithinTimeSpace
    (M : Machine Q) (t s : ℕ → ℕ) : Prop :=
  ∀ x : Input, ∃ k,
    k ≤ t x.length ∧ M.HaltedBy x k ∧
      M.UsesSpaceThrough x k (s x.length)

/-- Exact largeness property used by the Section 7 contradiction: accepted
inputs occur at arbitrarily large values of the prescribed geometric time bound. -/
def Machine.AcceptingTimeUnbounded
    (M : Machine Q) (t : ℕ → ℕ) : Prop :=
  ∀ K, ∃ x : Input, M.Accepts x ∧ K ≤ t x.length

/-- Two-state accept-all scanner used by the existential repaired theorem. -/
inductive ScanState
  | scan
  | accept
  deriving DecidableEq

instance : Inhabited ScanState := ⟨.scan⟩

/-- Scan right over binary symbols; on the first blank, perform one write step
into the accepting state, which then halts. -/
def scanTransition : Turing.TM0.Machine Symbol ScanState
  | .scan, .blank => some (.accept, .write .blank)
  | .scan, .zero => some (.scan, .move .right)
  | .scan, .one => some (.scan, .move .right)
  | .accept, _ => none

/-- The finite-supported TM0 wrapper for `scanTransition`. -/
def scanRightMachine : Machine ScanState where
  transition := scanTransition
  states := {ScanState.scan, ScanState.accept}
  supports := by
    constructor
    · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    · intro q a q' s h hq
      cases q' <;> simp
  accepting := {ScanState.accept}
  accepting_subset := by
    intro q hq
    simp at hq
    simp [hq]

end BoundedTM

/-- One fixed glue physics and one fixed tile inventory; only the finite seed
may depend on the input. -/
structure SimulatorFamily (Label : Type*) [DecidableEq Label] where
  glue : GluePhysics Label
  tileSet : Finset (TTy Label)
  system : BoundedTM.Input → System 2 Label
  same_glue : ∀ x, (system x).glue = glue
  same_tileSet : ∀ x, (system x).tileSet = tileSet
  temperatureOne : ∀ x, (system x).TemperatureOne

/-- Integer-coordinate half-open rectangle `[0,width) × [0,height)`. -/
def rectangle (width height : ℕ) : Set Pos :=
  {p | 0 ≤ p 0 ∧ p 0 < (width : ℤ) ∧
       0 ≤ p 1 ∧ p 1 < (height : ℤ)}

/-- Literal final window of Theorem 1.2. The subtraction `t(n)-1` is natural
(truncated), exactly as in the printed natural-number formula. -/
def finalWindow (t B : ℕ → ℕ) (n : ℕ) : Set Pos :=
  let b := B n * (t n - 1)
  {p | (b : ℤ) + 1 ≤ p 0 ∧ p 0 < ((b + B n : ℕ) : ℤ) ∧
       0 ≤ p 1 ∧ p 1 < (B n : ℤ)}

/-- At least one `H` occurs, and every occurrence of `H` is on the globally
rightmost occupied column. This is the literal positive side of the printed
biconditional; rejection is not strengthened to “no H anywhere.” -/
def HasAnswerOnRightmostColumn
    {Label : Type*} [DecidableEq Label]
    (a : Raw Label) (H : TTy Label) : Prop :=
  (∃ p, a p = some H) ∧
    ∀ p, a p = some H → ∀ q ∈ a.support, q 0 ≤ p 0

/-- Literal conditions 1–2 of printed Theorem 1.2, including `B(n) ≥ s(n)`,
one common inventory/glue physics, all producible terminal outcomes, the exact
last-slab window, and the complete rightmost-H predicate iff acceptance. -/
def BoundedSimulation
    {Q : Type w} [Inhabited Q] [DecidableEq Q]
    (M : BoundedTM.Machine Q) (t s B : ℕ → ℕ)
    {Label : Type v} [DecidableEq Label]
    (F : SimulatorFamily Label) (H : TTy Label) : Prop :=
  (∀ n, s n ≤ B n) ∧
  H ∈ F.tileSet ∧
  ∀ x : BoundedTM.Input,
    (F.system x).seed.support ⊆ rectangle (B x.length) (B x.length) ∧
    ∀ a : (F.system x).State,
      (F.system x).Producible a → (F.system x).Terminal a →
        a.1.support ⊆ rectangle (t x.length * B x.length) (B x.length) ∧
        (a.1.support ∩ finalWindow t B x.length).Nonempty ∧
        (HasAnswerOnRightmostColumn a.1 H ↔ M.Accepts x)

/-- Two fresh labels: horizontal `H→t₁` and vertical `t₁/t₂`. -/
abbrev Section7Label (Label : Type*) := Sum Label (Fin 2)

/-- Old glue strengths are retained; each fresh glue has strength one. -/
def section7Physics {Label : Type*} (G : GluePhysics Label) :
    GluePhysics (Section7Label Label) :=
  match G with
  | ⟨strength⟩ =>
      ⟨fun tag =>
        match tag with
        | .inl old => strength old
        | .inr _ => 1⟩

/-- Retag old labels. The distinguished tile `H` alone receives the fresh
horizontal glue on its east face. -/
noncomputable def retagTile
    {Label : Type*} [DecidableEq Label]
    (H tile : TTy Label) : TTy (Section7Label Label) :=
  fun d =>
    if tile = H ∧ d = east then some (Sum.inr 0)
    else (tile d).map Sum.inl

/-- Fresh starter `t₁`: west horizontal glue and north vertical glue. -/
def rayStart (Label : Type*) : TTy (Section7Label Label) :=
  mkTile (some (Sum.inr 1)) none none (some (Sum.inr 0))

/-- Fresh vertical repeater `t₂`. -/
def rayUp (Label : Type*) : TTy (Section7Label Label) :=
  mkTile (some (Sum.inr 1)) none (some (Sum.inr 1)) none

/-- Uniform augmented inventory; cardinality is at most `|V|+2`. -/
noncomputable def section7Inventory
    {Label : Type*} [DecidableEq Label]
    (V : Finset (TTy Label)) (H : TTy Label) :
    Finset (TTy (Section7Label Label)) :=
  (V.image (retagTile H)) ∪ {rayStart Label, rayUp Label}

/-- Alignment repair: shift east by `B` exactly for even prescribed time. -/
def parityShift (time B : ℕ) : Pos :=
  ![if time % 2 = 0 then (B : ℤ) else 0, 0]

/-- Recode any occurrence of `H` already present in the seed. -/
noncomputable def retagAssembly
    {Label : Type*} [DecidableEq Label]
    (H : TTy Label) (a : Raw Label) : Raw (Section7Label Label) :=
  fun p => (a p).map (retagTile H)

/-- Recode and parity-translate the input seed. -/
noncomputable def section7Seed
    {Label : Type*} [DecidableEq Label]
    (H : TTy Label) (time B : ℕ) (a : Raw Label) :
    Raw (Section7Label Label) :=
  (retagAssembly H a).translate (parityShift time B)

/-- Construction identity for one uniform Section 7 augmented family. No shape
or terminal conclusion is stored in this predicate. -/
def IsSection7Augmentation
    {Label : Type v} [DecidableEq Label]
    (F : SimulatorFamily Label) (H : TTy Label)
    (t B : ℕ → ℕ)
    (F' : SimulatorFamily (Section7Label Label)) : Prop :=
  F'.glue = section7Physics F.glue ∧
  F'.tileSet = section7Inventory F.tileSet H ∧
  ∀ x, (F'.system x).seed =
    section7Seed H (t x.length) (B x.length) (F.system x).seed

/-- Section 7's footnote-35 decoder: empty is undefined and every nonempty
content maps to one fixed target tile. -/
def ConstantOccupancyDecoder
    {A B : Type*} {m : ℕ+}
    (R : Representation 2 2 m A B) (target : B) : Prop :=
  R.EmptyUndefined ∧
    ∀ c, c.support.Nonempty → R.decode c = some target

end MW17

end

/- Original source header (imports hoisted):
import Definitions.Def_MW17_shape
-/
/- Source module: Lemmas.ShapeFacts -/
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

/- Original source header (imports hoisted):
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
-/
/- Source module: lemmas.RepKey -/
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

/- Original source header (imports hoisted):
import Definitions.Def_MW17_defs
-/
/- Source module: lemmas.TNPrefix -/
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

theorem lval_injective {a b : ℕ} (ha : a ≤ N + 1) (hb : b ≤ N + 1)
    (h : lval.{u} N a = lval.{u} N b) : a = b := by
  have hw := congrFun h west
  have he := congrFun h east
  unfold lval at hw he
  split_ifs at hw he <;>
    simp only [seedTile, armTile, cornerTile, columnTile, mkTile_west, mkTile_east,
      reduceCtorEq, Option.some.injEq] at hw he <;>
    first
      | omega
      | (have := glue_eq_of_lt N (by omega) (by omega) he; omega)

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

/-- If the `j`-th cell is empty in a producible `T_N` state, every tile lies strictly
before it. -/
theorem lt_of_vacant {τ : (system.{u} N).State} (h : (system.{u} N).Producible τ)
    {j : ℕ} (hj : τ.1 (lpos N j) = none) {p : Pos} {t : TileType 2 (GluePort (Label.{u} N))}
    (hp : τ.1 p = some t) : ∃ n, n < j ∧ p = lpos N n := by
  obtain ⟨n, hn, _, hall⟩ := tinv_of_producible N h p t hp
  refine ⟨n, ?_, hn⟩
  by_contra hc
  exact hall j (by omega) hj

/-- Occupied cells of a producible `T_N` state are downward closed along `L`. -/
theorem occupied_of_le {τ : (system.{u} N).State} (h : (system.{u} N).Producible τ)
    {n : ℕ} (hn : τ.1 (lpos N n) ≠ none) {i : ℕ} (hi : i ≤ n) : τ.1 (lpos N i) ≠ none := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hn
  obtain ⟨n', hn', _, hall⟩ := tinv_of_producible N h _ t ht
  rw [← lpos_injective N hn'] at hall
  exact hall i hi

end FlippedL

end MW17

#print axioms MW17.FlippedL.step_key
#print axioms MW17.FlippedL.tinv_of_producible
#print axioms MW17.FlippedL.value_eq_lval
#print axioms MW17.FlippedL.lt_of_vacant
#print axioms MW17.FlippedL.occupied_of_le
#print axioms MW17.FlippedL.lval_injective
#print axioms MW17.FlippedL.lpos_injective

end

/- Original source header (imports hoisted):
import lemmas.TNPrefix
import Mathlib.Tactic.Linarith
-/
/- Source module: lemmas.Z3Zone -/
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

/- Original source header (imports hoisted):
import Definitions.Def_MW17_defs
-/
/- Source module: lemmas.NLarge -/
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

/-- If the blocks of one legal source state at the positions `pos i` decode to pairwise
distinct values `val i`, then there are at most `|S.tileSet| ^ (m^2)` such positions (given at
least two of them; with an empty inventory every block is empty, so two positions already
contradict distinctness). -/
theorem card_le_of_distinct_decodes {Label : Type v} [DecidableEq Label]
    {Y : Type w} (S : System 2 Label) (m : ℕ+)
    (R : Representation 2 2 m (TileType 2 (GluePort Label)) Y)
    (α : S.State) {ι : Type x} [Fintype ι] (pos : ι → Pos) (val : ι → Y)
    (hinj : Function.Injective val)
    (hdec : ∀ i, R.decode (extract m α.1 (pos i)) = some (val i))
    (htwo : 1 < Fintype.card ι) :
    Fintype.card ι ≤ S.tileSet.card ^ ((m : ℕ) ^ 2) := by
  classical
  rcases S.tileSet.eq_empty_or_nonempty with hempty | ⟨t0, ht0⟩
  · exfalso
    have hnone : ∀ p, α.1 p = none := by
      intro p
      cases hp : α.1 p with
      | none => rfl
      | some t =>
          have hmem := α.2.1 p t hp
          rw [hempty] at hmem
          simp at hmem
    have hext : ∀ i, extract m α.1 (pos i) = Configuration.empty := by
      intro i
      funext r
      exact hnone _
    obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card htwo
    apply hij
    apply hinj
    have hi := hdec i
    have hj := hdec j
    rw [hext] at hi hj
    exact Option.some.inj (hi.symm.trans hj)
  · let fillT : ι → Offset 2 m → TileType 2 (GluePort Label) :=
      fun i r => (extract m α.1 (pos i) r).getD t0
    have hfill : ∀ i r t, extract m α.1 (pos i) r = some t → fillT i r = t := by
      intro i r t h
      simp only [fillT, h, Option.getD_some]
    have hmem : ∀ i r, fillT i r ∈ S.tileSet := by
      intro i r
      cases h : extract m α.1 (pos i) r with
      | none =>
          simp only [fillT, h, Option.getD_none]
          exact ht0
      | some t =>
          rw [hfill i r t h]
          exact α.2.1 _ t h
    let F : ι → (Offset 2 m → S.tileSet) := fun i r => ⟨fillT i r, hmem i r⟩
    have hFinj : Function.Injective F := by
      intro i j hF
      have hval : ∀ r, fillT i r = fillT j r := fun r =>
        congrArg Subtype.val (congrFun hF r)
      let joint : Content 2 m (TileType 2 (GluePort Label)) := fun r => some (fillT i r)
      have hi : Configuration.IsSubconfiguration (extract m α.1 (pos i)) joint := by
        intro r t ht
        simp only [joint, hfill i r t ht]
      have hj : Configuration.IsSubconfiguration (extract m α.1 (pos j)) joint := by
        intro r t ht
        simp only [joint, hval r, hfill j r t ht]
      exact hinj (R.decode_eq_of_common_extension hi hj (hdec i) (hdec j))
    have hcard : Fintype.card (Offset 2 m → S.tileSet) =
        S.tileSet.card ^ ((m : ℕ) ^ 2) := by
      simp only [Offset, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    rw [← hcard]
    exact Fintype.card_le_of_injective F hFinj

/-! ## 2. The `N + 3`-tile prefix of the flipped L is producible -/

namespace FlippedL

variable (N : ℕ)

/-- Position `(k + 1, 0)` of the arm tile `h_k`. -/
def armPos (k : ℕ) : Pos := ![(k : ℤ) + 1, 0]

/-- Position `(N + 1, 0)` of the corner tile. -/
def cornerPos : Pos := ![(N : ℤ) + 1, 0]

/-- Position `(N + 1, 1)` of the first column tile. -/
def columnPos : Pos := ![(N : ℤ) + 1, 1]

/-- The labelled arm node `((k + 1, 0), h_k)`. -/
def armNode (k : ℕ) : Pos × TileType 2 (GluePort (Label.{u} N)) := (armPos k, armTile N k)

/-- The route after the seed: the `N` arm tiles, the corner, one column tile. -/
def prefixTail : List (Pos × TileType 2 (GluePort (Label.{u} N))) :=
  (List.range' 0 N).map (armNode.{u} N) ++
    [(cornerPos N, cornerTile.{u} N), (columnPos N, columnTile.{u} N)]

theorem translate_west_step (x y : ℤ) :
    Position.translate west.step (![x + 1, y] : Pos) = ![x, y] := by
  funext i
  fin_cases i <;>
    simp [Position.translate, Direction.step, west, AxisSign.coefficient]

theorem translate_south_step (x : ℤ) :
    Position.translate south.step (![x, 1] : Pos) = ![x, 0] := by
  funext i
  fin_cases i <;>
    simp [Position.translate, Direction.step, south, AxisSign.coefficient]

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

/-- The route from a parent at `(a, 0)` with east glue `g_a` through the arm tiles
`h_a, ..., h_{N-1}`, the corner and one column tile is a positive labelled path. -/
theorem chain_from (n a : ℕ) (hna : a + n = N)
    (parent : Pos × TileType 2 (GluePort (Label.{u} N)))
    (hpos : parent.1 = ![(a : ℤ), 0]) (heast : parent.2 east = some (glue.{u} N a)) :
    PositiveLabeledPath (system.{u} N).glue.interactionLaw parent
      ((List.range' a n).map (armNode.{u} N) ++
        [(cornerPos N, cornerTile.{u} N), (columnPos N, columnTile.{u} N)]) := by
  induction n generalizing a parent with
  | zero =>
      have ha : a = N := by omega
      rw [ha] at hpos heast
      simp only [List.range'_zero, List.map_nil, List.nil_append]
      refine .cons (routeStep N west (glue.{u} N N) ?_ rfl heast)
        (.cons (routeStep N south (glue.{u} N (N + 1)) ?_ rfl rfl) (.nil _))
      · rw [hpos]
        exact translate_west_step _ _
      · exact translate_south_step _
  | succ n ih =>
      rw [List.range'_succ, List.map_cons, List.cons_append]
      refine .cons (routeStep N west (glue.{u} N a) ?_ rfl heast)
        (ih (a + 1) (by omega) _ ?_ rfl)
      · rw [hpos]
        exact translate_west_step _ _
      · show armPos a = _
        simp [armPos]

theorem armPos_zero_ne (k : ℕ) : armPos k ≠ Position.origin := by
  intro h
  have h0 := congrFun h 0
  simp [armPos] at h0
  omega

theorem cornerPos_ne_origin : cornerPos N ≠ Position.origin := by
  intro h
  have h0 := congrFun h 0
  simp [cornerPos] at h0
  omega

theorem columnPos_ne_origin : columnPos N ≠ Position.origin := by
  intro h
  have h0 := congrFun h 0
  simp [columnPos] at h0
  omega

theorem prefixTail_ne_origin :
    ∀ node ∈ prefixTail.{u} N, node.1 ≠ Position.origin := by
  intro node hnode
  simp only [prefixTail, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hnode
  rcases hnode with ⟨k, _, rfl⟩ | rfl | rfl
  · exact armPos_zero_ne k
  · exact cornerPos_ne_origin N
  · exact columnPos_ne_origin N

theorem prefixTail_nodup : ((prefixTail.{u} N).map Prod.fst).Nodup := by
  have hmap : (prefixTail.{u} N).map Prod.fst =
      (List.range' 0 N).map armPos ++ [cornerPos N, columnPos N] := by
    simp [prefixTail, armNode, Function.comp_def]
  rw [hmap, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · refine List.Nodup.map (fun k k' h => ?_) (List.nodup_range' 1)
    have h0 := congrFun h 0
    simp [armPos] at h0
    exact h0
  · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
    intro hmem
    have hc : cornerPos N = columnPos N := by simpa using hmem
    have h1 := congrFun hc 1
    simp [cornerPos, columnPos] at h1
  · intro a ha b hb hab
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    rw [List.mem_range'_1] at hk
    have h0 := congrFun hab 0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> simp [armPos, cornerPos, columnPos] at h0 <;> omega

theorem prefixTail_inventory :
    ∀ node ∈ prefixTail.{u} N, node.2 ∈ (system.{u} N).tileSet := by
  intro node hnode
  simp only [prefixTail, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hnode
  show node.2 ∈ tileSet N
  rcases hnode with ⟨k, hk, rfl⟩ | rfl | rfl
  · rw [List.mem_range'_1] at hk
    simp only [armNode, tileSet, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    exact Or.inr (Or.inr (Or.inr ⟨k, by omega, rfl⟩))
  · simp [tileSet]
  · simp [tileSet]

theorem seedState_val : (system.{u} N).seedState.1 = seed.{u} N := rfl

/-- **FlippedL producibility.**  The `N + 3`-tile prefix of the flipped L (seed at the origin,
arm tiles `h_k` at `(k + 1, 0)` for `k < N`, the corner at `(N + 1, 0)` and a column tile at
`(N + 1, 1)`) is contained in a producible state of `T_N`. -/
theorem exists_prefix_state :
    ∃ τ : (system.{u} N).State, (system.{u} N).Producible τ ∧
      τ.1 Position.origin = some (seedTile.{u} N) ∧
      (∀ k < N, τ.1 (armPos k) = some (armTile.{u} N k)) ∧
      τ.1 (cornerPos N) = some (cornerTile.{u} N) ∧
      τ.1 (columnPos N) = some (columnTile.{u} N) := by
  have hparent : (system.{u} N).seedState.1 Position.origin = some (seedTile.{u} N) := by
    rw [seedState_val]
    exact System.SingletonRoot.raw_root _ _
  have hchain : PositiveLabeledPath (system.{u} N).glue.interactionLaw
      (Position.origin, seedTile.{u} N) (prefixTail.{u} N) := by
    refine chain_from N N 0 (by omega) _ ?_ rfl
    funext i
    fin_cases i <;> rfl
  have hvacant : ∀ node ∈ prefixTail.{u} N,
      Configuration.Vacant (system.{u} N).seedState.1 node.1 := by
    intro node hnode
    rw [seedState_val]
    exact System.SingletonRoot.raw_of_ne _ (prefixTail_ne_origin N node hnode)
  obtain ⟨finish, hprod, hplaced, hoff⟩ :=
    System.replayPositivePath (system.{u} N) rfl (system.{u} N).seedState
      (Position.origin, seedTile.{u} N) (prefixTail.{u} N) hparent hchain
      (prefixTail_nodup N) (prefixTail_inventory N) hvacant
  refine ⟨finish, System.FiniteProduces.toProduces _ hprod, ?_, ?_, ?_, ?_⟩
  · rw [hoff Position.origin ?_]
    · exact hparent
    · intro hmem
      obtain ⟨node, hnode, heq⟩ := List.mem_map.mp hmem
      exact prefixTail_ne_origin N node hnode heq
  · intro k hk
    exact hplaced (armNode N k) (List.mem_append_left _
      (List.mem_map.mpr ⟨k, List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩, rfl⟩))
  · exact hplaced (cornerPos N, cornerTile.{u} N) (List.mem_append_right _ (by simp))
  · exact hplaced (columnPos N, columnTile.{u} N) (List.mem_append_right _ (by simp))

/-! ## 3. The `N + 3` prefix tiles are pairwise distinct -/

/-- Index of the prefix: `none` the seed, `some k` the arm tile `h_k`, `false` the corner,
`true` the column tile. -/
abbrev PrefixIndex := Option (Fin N) ⊕ Bool

/-- Position of a prefix tile. -/
def prefixPos : PrefixIndex N → Pos
  | .inl none => Position.origin
  | .inl (some k) => armPos k
  | .inr false => cornerPos N
  | .inr true => columnPos N

/-- Tile type of a prefix tile. -/
def prefixVal : PrefixIndex N → TileType 2 (GluePort (Label.{u} N))
  | .inl none => seedTile N
  | .inl (some k) => armTile N k
  | .inr false => cornerTile N
  | .inr true => columnTile N

theorem card_prefixIndex : Fintype.card (PrefixIndex N) = N + 3 := by
  simp [PrefixIndex, Fintype.card_sum, Fintype.card_option]

theorem glue_inj {a b : ℕ} (ha : a < N + 2) (hb : b < N + 2)
    (h : glue.{u} N a = glue.{u} N b) : a = b := by
  have h' := congrArg (fun x => x.down.val) h
  simp only [glue, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  exact h'

theorem prefixVal_injective : Function.Injective (prefixVal.{u} N) := by
  intro i j h
  have hw := congrFun h west
  have he := congrFun h east
  rcases i with (_ | k) | (_ | _) <;> rcases j with (_ | k') | (_ | _) <;>
    simp only [prefixVal, seedTile, armTile, cornerTile, columnTile, mkTile,
      west, east] at hw he <;>
    simp at hw he ⊢
  all_goals first
    | done
    | (have := glue_inj N (by omega) (by omega) hw; exact Fin.ext this)

end FlippedL

/-! ## 4. THEOREM N-LARGE -/

/-- **THEOREM N-LARGE.**  If `S` simulates `T_N` in the node's tile-type-level sense at block
size `m`, then `N + 3 ≤ |S.tileSet| ^ (m^2)`. -/
theorem n_large {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hEP : Simulation.EquivalentProductions R (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N)) :
    N + 3 ≤ S.tileSet.card ^ ((m : ℕ) ^ 2) := by
  obtain ⟨τ, hτ, h0, harm, hc, hcol⟩ := FlippedL.exists_prefix_state.{u} N
  obtain ⟨α, _, hrep⟩ := hEP.image_complete hτ
  have hdec : ∀ i, R.decode (extract m α.1 (FlippedL.prefixPos N i)) =
      some (FlippedL.prefixVal.{u} N i) := by
    intro i
    have hi := congrFun hrep (FlippedL.prefixPos N i)
    rw [Representation.represented_apply, SliceEmbedding.sameDimension_embed] at hi
    rw [hi]
    rcases i with (_ | k) | (_ | _)
    · exact h0
    · exact harm k k.isLt
    · exact hc
    · exact hcol
  have hbound := card_le_of_distinct_decodes S m R α (FlippedL.prefixPos N)
    (FlippedL.prefixVal.{u} N) (FlippedL.prefixVal_injective N) hdec
    (by rw [FlippedL.card_prefixIndex]; omega)
  rwa [FlippedL.card_prefixIndex] at hbound

/-! ## 5. Corollaries for the Section 6 node -/

/-- The conclusion of `MW17.section6_blocker` holds whenever `|S.tileSet| ^ (m^2) < N + 3`:
there the simulation hypothesis is inconsistent by N-LARGE.  Temperature one and the node's
lower bound on `N` are not needed. -/
theorem section6_blocker_of_card_pow_lt {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (hsmall : S.tileSet.card ^ ((m : ℕ) ^ 2) < N + 3) :
    ∃ α : S.State, S.Producible α ∧ (∀ p ∈ α.1.support, p 1 ≠ hHeight m) ∧
      ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1 :=
  absurd (n_large S N m R hEP) (Nat.not_le.mpr hsmall)

/-- `MW17.section6_blocker` with its exact hypotheses at block size `m = 1`: since
`20 * (|S.tileSet| + 1) ≤ N` gives `|S.tileSet| ^ 1 < N + 3`, the hypotheses are inconsistent. -/
theorem section6_blocker_m_one {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (_htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N)
    (R : Tile.Blocks.Representation 2 2 1 (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N)) :
    ∃ α : S.State, S.Producible α ∧ (∀ p ∈ α.1.support, p 1 ≠ hHeight 1) ∧
      ∀ P : List (PTile Label), HSuccessful S 1 P → ConflictsWith P α.1 := by
  refine section6_blocker_of_card_pow_lt S N 1 R hEP ?_
  simp only [PNat.one_coe, one_pow, pow_one]
  omega

end MW17

#print axioms MW17.card_le_of_distinct_decodes
#print axioms MW17.FlippedL.exists_prefix_state
#print axioms MW17.FlippedL.prefixVal_injective
#print axioms MW17.n_large
#print axioms MW17.section6_blocker_of_card_pow_lt
#print axioms MW17.section6_blocker_m_one

end

/- Original source header (imports hoisted):
import lemmas.TNPrefix
import lemmas.NLarge
-/
/- Source module: lemmas.Alive -/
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

/-- **Alive.**  From every producible state `β` of `S`, every target cell `(k, 0)`,
`1 ≤ k ≤ N + 1`, is reached by the represented image (slice `sameDimension 2`) of some
producible extension of `β`. -/
def Alive {Label : Type v} [DecidableEq Label] {N : ℕ} {m : ℕ+}
    (R : Representation 2 2 m (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (S : System 2 Label) : Prop :=
  ∀ β : S.State, S.Producible β → ∀ k : ℕ, 1 ≤ k → k ≤ N + 1 →
    ∃ γ : S.State, S.Produces β γ ∧ S.Producible γ ∧
      R.represented (SliceEmbedding.sameDimension 2) γ.1 (FlippedL.lpos N k) ≠ none

/-- **Equivalent productions are alive**: a terminal extension exists, its image is a terminal
producible `T_N` state, and such a state contains the whole horizontal arm. -/
theorem alive_of_equivalentProductions {Label : Type v} [DecidableEq Label] {N : ℕ} {m : ℕ+}
    {R : Representation 2 2 m (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N)))}
    {S : System 2 Label}
    (hEP : Simulation.EquivalentProductions R (SliceEmbedding.sameDimension 2) S
      (FlippedL.system.{u} N)) :
    Alive R S := by
  intro β hβ k _ hkN
  obtain ⟨γ, hβγ, hterm⟩ := S.exists_terminalExtension β
  have hγ : S.Producible γ := System.Produces.trans S hβ hβγ
  obtain ⟨τ, hτ, hτterm, hτv⟩ := hEP.terminal_sound hγ hterm
  refine ⟨γ, hβγ, hγ, ?_⟩
  rw [← hτv]
  exact FlippedL.terminal_full N hτ hτterm k hkN

/-- **The open step of GB4.**  No temperature-one planar system `S` with `20 (q + 1) ≤ N` has
a production core against `T_N` that is `Alive`. -/
def OpenStep : Prop :=
  ∀ {Label : Type v} [DecidableEq Label] (S : System 2 Label), S.TemperatureOne →
    ∀ N : ℕ, 20 * (S.tileSet.card + 1) ≤ N → ∀ (m : ℕ+)
      (R : Representation 2 2 m (TileType 2 (GluePort Label))
        (TileType 2 (GluePort (FlippedL.Label.{u} N)))),
      Simulation.ProductionCore R (SliceEmbedding.sameDimension 2) S (FlippedL.system.{u} N) →
      Alive R S → False

/-- `OpenStep` gives the exact statement of `MW17.section6_blocker`. -/
theorem section6_blocker_of_openStep (h : OpenStep.{u, v}) {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N)) :
    ∃ α : S.State, S.Producible α ∧ (∀ p ∈ α.1.support, p 1 ≠ hHeight m) ∧
      ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1 :=
  (h S htemp N hN m R hEP.productionCore (alive_of_equivalentProductions hEP)).elim

end MW17

#print axioms MW17.FlippedL.terminal_full
#print axioms MW17.alive_of_equivalentProductions
#print axioms MW17.section6_blocker_of_openStep

end

/- Original source header (imports hoisted):
import lemmas.TNPrefix
-/
/- Source module: lemmas.M2Core -/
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

variable {d : ℕ} {P : Type*}

/-- Place the tiles of a list in order. -/
def grow (c : RawAssembly d P) : List (Position d × TileType d P) → RawAssembly d P
  | [] => c
  | n :: rest => grow (c.place n.1 n.2) rest

theorem grow_append (c : RawAssembly d P) (l1 l2 : List (Position d × TileType d P)) :
    grow c (l1 ++ l2) = grow (grow c l1) l2 := by
  induction l1 generalizing c with
  | nil => rfl
  | cons n rest ih => exact ih _

theorem grow_singleton (c : RawAssembly d P) (n : Position d × TileType d P) :
    grow c [n] = c.place n.1 n.2 := rfl

theorem grow_of_not_mem {c : RawAssembly d P} {l : List (Position d × TileType d P)}
    {p : Position d} (h : p ∉ l.map Prod.fst) : grow c l p = c p := by
  induction l generalizing c with
  | nil => rfl
  | cons n rest ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at h
      show grow (c.place n.1 n.2) rest p = c p
      rw [ih h.2, Configuration.place_of_ne c n.2 h.1]

theorem grow_of_mem {c : RawAssembly d P} {l : List (Position d × TileType d P)}
    (hl : (l.map Prod.fst).Nodup) {n : Position d × TileType d P} (hn : n ∈ l) :
    grow c l n.1 = some n.2 := by
  induction l generalizing c with
  | nil => cases hn
  | cons a rest ih =>
      rw [List.map_cons, List.nodup_cons] at hl
      show grow (c.place a.1 a.2) rest n.1 = some n.2
      rcases List.mem_cons.mp hn with rfl | hn
      · rw [grow_of_not_mem hl.1, Configuration.place_same]
      · exact ih hl.2 hn

end Grow

section Replay

variable {Label : Type v} [DecidableEq Label] (S : System 2 Label)

theorem fp_trans {a b c : S.State} (h1 : S.FiniteProduces a b) (h2 : S.FiniteProduces b c) :
    S.FiniteProduces a c :=
  Relation.ReflTransGen.trans h1 h2

/-- Temperature-one replay of a positive labelled route, with the exact resulting value. -/
theorem replay_grow (htemp : S.TemperatureOne) (current : S.State) (parent : PTile Label)
    (tail : List (PTile Label)) (hparent : current.1 parent.1 = some parent.2)
    (hchain : PositiveLabeledPath S.glue.interactionLaw parent tail)
    (hnodup : (tail.map Prod.fst).Nodup) (hinv : ∀ n ∈ tail, n.2 ∈ S.tileSet)
    (hvac : ∀ n ∈ tail, current.1 n.1 = none) :
    ∃ F : S.State, S.FiniteProduces current F ∧ F.1 = grow current.1 tail := by
  obtain ⟨F, hF, hpl, hoff⟩ :=
    System.replayPositivePath S htemp current parent tail hparent hchain hnodup hinv hvac
  refine ⟨F, hF, funext fun p => ?_⟩
  by_cases hp : p ∈ tail.map Prod.fst
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hp
    rw [hpl n hn, grow_of_mem hnodup hn]
  · rw [hoff p hp, grow_of_not_mem hp]

end Replay

/-! ## Images of producible states -/

section Image

variable {Label : Type v} [DecidableEq Label] {S : System 2 Label} {N : ℕ} {m : ℕ+}
  {R : Representation 2 2 m (TileType 2 (GluePort Label))
    (TileType 2 (GluePort (FlippedL.Label.{u} N)))}
  (hcore : Simulation.ProductionCore R (SliceEmbedding.sameDimension 2) S
    (FlippedL.system.{u} N))

include hcore

theorem img_sound {α : S.State} (hα : S.Producible α) :
    ∃ τ : (FlippedL.system.{u} N).State, (FlippedL.system.{u} N).Producible τ ∧
      ∀ q, τ.1 q = R.decode (extract m α.1 q) := by
  obtain ⟨τ, hτ, hτv⟩ := hcore.sound α hα
  refine ⟨τ, hτ, fun q => ?_⟩
  rw [hτv]
  rfl

/-- A decoded block at `(j, 0)` carries `lval N j`. -/
theorem img_val {α : S.State} (hα : S.Producible α) {j : ℕ}
    {t : TileType 2 (GluePort (FlippedL.Label.{u} N))}
    (h : R.decode (extract m α.1 (FlippedL.lpos N j)) = some t) :
    t = FlippedL.lval.{u} N j := by
  obtain ⟨τ, hτ, hτv⟩ := img_sound hcore hα
  exact FlippedL.value_eq_lval N hτ (by rw [hτv]; exact h)

/-- If `(j, 0)` is not decoded, every decoded cell lies strictly before `j` on `L`. -/
theorem img_lt {α : S.State} (hα : S.Producible α) {j : ℕ}
    (h : R.decode (extract m α.1 (FlippedL.lpos N j)) = none) {q : Pos}
    {t : TileType 2 (GluePort (FlippedL.Label.{u} N))}
    (hq : R.decode (extract m α.1 q) = some t) : ∃ n, n < j ∧ q = FlippedL.lpos N n := by
  obtain ⟨τ, hτ, hτv⟩ := img_sound hcore hα
  exact FlippedL.lt_of_vacant N hτ (by rw [hτv]; exact h) (by rw [hτv]; exact hq)

/-- Every decoded cell is a cell of `L`. -/
theorem img_lpos {α : S.State} (hα : S.Producible α) {q : Pos}
    {t : TileType 2 (GluePort (FlippedL.Label.{u} N))}
    (hq : R.decode (extract m α.1 q) = some t) : ∃ n, q = FlippedL.lpos N n := by
  obtain ⟨τ, hτ, hτv⟩ := img_sound hcore hα
  obtain ⟨n, hn, -, -⟩ := FlippedL.tinv_of_producible N hτ q t (by rw [hτv]; exact hq)
  exact ⟨n, hn⟩

/-- Decoded cells are downward closed along `L`. -/
theorem img_occ_le {α : S.State} (hα : S.Producible α) {n : ℕ}
    (hn : R.decode (extract m α.1 (FlippedL.lpos N n)) ≠ none) {i : ℕ} (hi : i ≤ n) :
    R.decode (extract m α.1 (FlippedL.lpos N i)) ≠ none := by
  obtain ⟨τ, hτ, hτv⟩ := img_sound hcore hα
  rw [← hτv] at hn ⊢
  exact FlippedL.occupied_of_le N hτ hn hi

omit [DecidableEq Label] hcore in
theorem lpos_ne_origin {j : ℕ} (hj : 1 ≤ j) : FlippedL.lpos N j ≠ Position.origin := by
  intro h
  rw [← FlippedL.lpos_zero N] at h
  have := FlippedL.lpos_injective N h
  omega

omit hcore in
theorem seedState_val_T : (FlippedL.system.{u} N).seedState.1 = FlippedL.seed.{u} N := rfl

/-- Completeness at the `T_N` seed. -/
theorem seed_preimage :
    ∃ α0 : S.State, S.Producible α0 ∧
      R.represented (SliceEmbedding.sameDimension 2) α0.1 = FlippedL.seed.{u} N := by
  obtain ⟨α0, h0, himg⟩ :=
    hcore.complete (FlippedL.system.{u} N).seedState (System.seed_producible _)
  exact ⟨α0, h0, himg⟩

/-- Seed normalisation: the seed of `S` decodes to nothing at `(j, 0)`, `j ≥ 1`. -/
theorem seed_image_none {j : ℕ} (hj : 1 ≤ j) :
    R.decode (extract m S.seed (FlippedL.lpos N j)) = none := by
  obtain ⟨α0, h0, himg⟩ := seed_preimage hcore
  have hsub : Configuration.IsSubconfiguration S.seed α0.1 :=
    System.Produces.isSubconfiguration S h0
  cases hval : R.decode (extract m S.seed (FlippedL.lpos N j)) with
  | none => rfl
  | some t =>
      exfalso
      have h1 := R.represented_mono (SliceEmbedding.sameDimension 2) hsub
        (FlippedL.lpos N j) t (by simpa using hval)
      rw [himg, FlippedL.seed, System.SingletonRoot.raw_of_ne _ (lpos_ne_origin hj)] at h1
      cases h1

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

/-- **Halo.**  If `(j, 0)` is not decoded (`1 ≤ j ≤ N + 1`), every tile lies in a block of
column at most `j`, and in block row `0` when its block column is `j`. -/
theorem halo {α : S.State} (hα : S.Producible α) {j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N + 1)
    (hnone : R.decode (extract m α.1 (FlippedL.lpos N j)) = none) {c : Pos}
    (hc : α.1 c ≠ none) :
    blockIndex m c 0 ≤ j ∧ (blockIndex m c 0 = j → blockIndex m c 1 = 0) := by
  have hocc : OccupiedBlock m α.1 (blockIndex m c) :=
    (occupiedBlock_iff_exists_physical α.1 _).mpr ⟨c, (mem_cells_iff m _ c).mpr rfl, hc⟩
  by_cases hb : blockIndex m c = Position.origin
  · rw [hb]
    simp only [Position.origin_apply]
    omega
  · obtain ⟨q, hq, hface⟩ :=
      MapsCleanlyTo.nearRepresented_of_occupiedBlock (hcore.clean α hα) hb hocc
    rw [SliceEmbedding.sameDimension_embed] at hface
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hq
    obtain ⟨n, hn, rfl⟩ := img_lt hcore hα hnone (q := q) (t := t) (by simpa using ht)
    have hq0 : FlippedL.lpos N n 0 = n := by
      rcases FlippedL.lpos_coords N n with ⟨_, b, _⟩ | ⟨a, _, _⟩
      · exact b
      · omega
    have hq1 : FlippedL.lpos N n 1 = 0 := by
      rcases FlippedL.lpos_coords N n with ⟨_, _, c⟩ | ⟨a, _, _⟩
      · exact c
      · omega
    rcases hface with heq | ⟨e, he⟩
    · rw [heq, hq0, hq1]
      omega
    · have h0 := congrFun he 0
      have h1 := congrFun he 1
      simp only [Position.translate_apply] at h0 h1
      rw [hq0] at h0
      rw [hq1] at h1
      rcases dir_cases e with rfl | rfl | rfl | rfl <;>
        simp only [east_step_zero, east_step_one, west_step_zero, west_step_one,
          north_step_zero, north_step_one, south_step_zero, south_step_one] at h0 h1 <;>
        omega

end Image

/-! ## Entries and the transplant/cross lemma -/

section Cross

variable {Label : Type v} [DecidableEq Label]

/-- An entry at column `k` with datum `(P, y)`: a finitely produced state `D` with block
`(k, 0)` empty and the tile `P` at `(mk - 1, y)`, and a positive labelled route from that tile,
lying inside block `(k, 0)`, whose growth on `D` decodes block `(k, 0)`. -/
def IsEntry (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (k : ℕ) (P : TileType 2 (GluePort Label)) (y : ℤ) : Prop :=
  ∃ (D : S.State) (seg : List (PTile Label)),
    S.FiniteProduces S.seedState D ∧
    D.1 ![scaleInt m * k - 1, y] = some P ∧
    (∀ c, blockIndex m c = FlippedL.lpos N k → D.1 c = none) ∧
    PositiveLabeledPath S.glue.interactionLaw (![scaleInt m * k - 1, y], P) seg ∧
    (seg.map Prod.fst).Nodup ∧ (∀ n ∈ seg, n.2 ∈ S.tileSet) ∧
    (∀ n ∈ seg, blockIndex m n.1 = FlippedL.lpos N k) ∧
    R.decode (extract m (grow D.1 seg) (FlippedL.lpos N k)) ≠ none

variable {S : System 2 Label} {N : ℕ} {m : ℕ+}
  {R : Representation 2 2 m (TileType 2 (GluePort Label))
    (TileType 2 (GluePort (FlippedL.Label.{u} N)))}
  (hcore : Simulation.ProductionCore R (SliceEmbedding.sameDimension 2) S
    (FlippedL.system.{u} N))

include hcore

/-- **CROSS.**  Two entries with the same datum at different columns `k, k' ≤ N + 1` are
impossible. -/
theorem cross (htemp : S.TemperatureOne) {k k' : ℕ} (hk : k ≤ N + 1) (hk' : k' ≤ N + 1)
    (hne : k ≠ k') {P : TileType 2 (GluePort Label)} {y : ℤ}
    (h1 : IsEntry S N m R k P y) (h2 : IsEntry S N m R k' P y) : False := by
  obtain ⟨D, seg, hD, hP, hemp, hch, hnd, hinv, hblk, hdec⟩ := h1
  obtain ⟨D', -, hD', hP', hemp', -, -, -, -, -⟩ := h2
  -- the donor decodes `lval k`
  obtain ⟨F, hF, hFv⟩ :=
    replay_grow S htemp D _ seg hP hch hnd hinv (fun n hn => hemp _ (hblk n hn))
  have hFprod : S.Producible F := Or.inl (fp_trans S hD hF)
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hdec
  have htk : t = FlippedL.lval.{u} N k := img_val hcore hFprod (by rw [hFv]; exact ht)
  -- translate the donor route to column `k'`
  obtain ⟨w, hw⟩ : ∃ w : Pos, w = ![(k' : ℤ) - k, 0] := ⟨_, rfl⟩
  have hpar : Position.translate (scaleVector m w) ![scaleInt m * k - 1, y] =
      ![scaleInt m * k' - 1, y] := by
    apply pos_ext
    · simp [hw, scaleVector]
      ring
    · simp [hw, scaleVector]
  have hlposT : FlippedL.lpos N k' = Position.translate w (FlippedL.lpos N k) := by
    rw [FlippedL.lpos_of_le N hk', FlippedL.lpos_of_le N hk]
    apply pos_ext <;> simp [hw]
  have hchT := hch.translate (scaleVector m w)
  dsimp only at hchT
  rw [hpar] at hchT
  have hblkT : ∀ n ∈ seg.map (fun n : PTile Label =>
      (Position.translate (scaleVector m w) n.1, n.2)),
      blockIndex m n.1 = FlippedL.lpos N k' := by
    intro n hn
    obtain ⟨n0, hn0, rfl⟩ := List.mem_map.mp hn
    rw [blockIndex_translate_scale, hblk n0 hn0, hlposT]
  have hmapT : (seg.map (fun n : PTile Label =>
      (Position.translate (scaleVector m w) n.1, n.2))).map Prod.fst =
      (seg.map Prod.fst).map (Position.translate (scaleVector m w)) := by
    simp [List.map_map, Function.comp_def]
  have hndT : ((seg.map (fun n : PTile Label =>
      (Position.translate (scaleVector m w) n.1, n.2))).map Prod.fst).Nodup := by
    rw [hmapT]
    exact hnd.map (Position.translate_injective _)
  obtain ⟨F', hF', hF'v⟩ := replay_grow S htemp D' _ _ hP' hchT hndT
    (by
      intro n hn
      obtain ⟨n0, hn0, rfl⟩ := List.mem_map.mp hn
      exact hinv n0 hn0)
    (fun n hn => hemp' _ (hblkT n hn))
  have hF'prod : S.Producible F' := Or.inl (fp_trans S hD' hF')
  -- the content of block `(k', 0)` after the transplant is the donor content
  have hext : extract m F'.1 (FlippedL.lpos N k') = extract m F.1 (FlippedL.lpos N k) := by
    rw [hlposT, ← extract_translate_scale m w (FlippedL.lpos N k) F.1]
    apply extract_eq_of_eq_on_cells
    intro p hp
    rw [mem_cells_iff] at hp
    obtain ⟨p0, rfl⟩ : ∃ p0, p = Position.translate (scaleVector m w) p0 :=
      ⟨_, (Position.translate_neg_left _ p).symm⟩
    rw [blockIndex_translate_scale] at hp
    have hb0 : blockIndex m p0 = FlippedL.lpos N k := Position.translate_injective w hp
    rw [Configuration.translate_apply, hF'v, hFv]
    by_cases hmem : p0 ∈ seg.map Prod.fst
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hmem
      rw [grow_of_mem hnd hn]
      exact grow_of_mem hndT (List.mem_map.mpr ⟨n, hn, rfl⟩)
    · have hmemT : Position.translate (scaleVector m w) p0 ∉
          (seg.map (fun n : PTile Label =>
            (Position.translate (scaleVector m w) n.1, n.2))).map Prod.fst := by
        rw [hmapT]
        intro h
        obtain ⟨c, hc, he⟩ := List.mem_map.mp h
        exact hmem (by rw [← Position.translate_injective _ he]; exact hc)
      rw [grow_of_not_mem hmemT, grow_of_not_mem hmem, hemp _ hb0,
        hemp' _ (by rw [blockIndex_translate_scale, hb0, ← hlposT])]
  have ht' : R.decode (extract m F'.1 (FlippedL.lpos N k')) = some t := by
    rw [hext, hFv]
    exact ht
  have htk' := img_val hcore hF'prod ht'
  exact hne (FlippedL.lval_injective N hk hk' (htk.symm.trans htk'))

/-- **Entry-datum pigeonhole.**  If every column `2..N+1` has an entry, then
`N ≤ |S.tileSet| * m`. -/
theorem card_le_of_entries (htemp : S.TemperatureOne)
    (hent : ∀ k, 2 ≤ k → k ≤ N + 1 → ∃ P y, P ∈ S.tileSet ∧ 0 ≤ y ∧ y < scaleInt m ∧
      IsEntry S N m R k P y) :
    N ≤ S.tileSet.card * (m : ℕ) := by
  classical
  choose! P y hP using hent
  have hcard := Finset.card_le_card_of_injOn (fun k => (P k, (y k).toNat))
    (s := Finset.Icc 2 (N + 1)) (t := S.tileSet ×ˢ Finset.range (m : ℕ))
    (by
      intro k hk
      rw [Finset.coe_Icc, Set.mem_Icc] at hk
      obtain ⟨h1, h2, h3, -⟩ := hP k hk.1 hk.2
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
      refine ⟨h1, ?_⟩
      simp only [scaleInt] at h3
      omega)
    (by
      intro k hk k' hk' heq
      rw [Finset.coe_Icc, Set.mem_Icc] at hk hk'
      simp only [Prod.mk.injEq] at heq
      by_contra hne
      have e1 := (hP k hk.1 hk.2).2.2.2
      have e2 := (hP k' hk'.1 hk'.2).2.2.2
      have hy : y k' = y k := by
        have a1 := (hP k hk.1 hk.2).2.1
        have a2 := (hP k' hk'.1 hk'.2).2.1
        have := heq.2
        omega
      rw [← heq.1, hy] at e2
      exact cross hcore htemp hk.2 hk'.2 hne e1 e2)
  simp only [Nat.card_Icc, Finset.card_product, Finset.card_range] at hcard
  omega

end Cross

end MW17

#print axioms MW17.img_val
#print axioms MW17.seed_image_none
#print axioms MW17.empty_undefined
#print axioms MW17.halo
#print axioms MW17.replay_grow
#print axioms MW17.cross
#print axioms MW17.card_le_of_entries

end

/- Original source header (imports hoisted):
import lemmas.M2Core
import Definitions.Def_Tile_ATAM_FiniteRun_r3
-/
/- Source module: lemmas.CeilingReplay -/
section
set_option autoImplicit false


/-!
Q2425: compatible merge of an arbitrary genuine finite placement history.

No temperature-one assumption is needed for this mechanical lemma: attachment
strength is monotone under immutable extension at any positive temperature.
This does NOT prove the historical MW17 blocker or any decoder statement.
-/

namespace MW17

open Tile Tile.ATAM

universe u

variable {d : ℕ} {Label : Type u} [DecidableEq Label]

/--
Replay every genuine event of a branching finite PlacementRun into a larger
legal ambient state, using a fixed raw ceiling containing the whole source
history. An ambient resident holding the prescribed complete tile is SKIPPED;
only an ambient vacancy produces a genuine CanAttach/OneStep.

The output is both below the fixed ceiling and above the source-history
finish. The ceiling is not required to be a legal state.
-/
theorem finite_history_replay_below
    (S : System d Label)
    (ceiling : RawAssembly d (GluePort Label))
    {start finish : S.State}
    {placements : List S.Placement}
    (history : S.PlacementRun start placements finish) :
    ∀ (ambient : S.State),
      Configuration.IsSubconfiguration start.1 ambient.1 →
      Configuration.IsSubconfiguration ambient.1 ceiling →
      Configuration.IsSubconfiguration finish.1 ceiling →
      ∃ delta : S.State,
        S.FiniteProduces ambient delta ∧
        Configuration.IsSubconfiguration finish.1 delta.1 ∧
        Configuration.IsSubconfiguration delta.1 ceiling := by
  induction history with
  | nil =>
      intro ambient hstart hambient _hfinish
      exact ⟨ambient, Relation.ReflTransGen.refl, hstart, hambient⟩
  | @cons before finish placement rest enabled tail ih =>
      intro ambient hbeforeAmbient hambientCeiling hfinishCeiling

      -- The actual next source state is contained in the actual final
      -- source state, hence in the fixed raw ceiling.
      have hnextFinish :
          Configuration.IsSubconfiguration
            (S.attachState before placement.position placement.tile enabled).1
            finish.1 :=
        tail.isSubconfiguration S
      have hnextCeiling :
          Configuration.IsSubconfiguration
            (S.attachState before placement.position placement.tile enabled).1
            ceiling :=
        hnextFinish.trans hfinishCeiling
      have hnextCell :
          (S.attachState before placement.position placement.tile enabled).1
              placement.position = some placement.tile := by
        rw [S.attachState_val]
        exact Configuration.place_same before.1
          placement.position placement.tile
      have hceilingCell :
          ceiling placement.position = some placement.tile :=
        hnextCeiling placement.position placement.tile hnextCell

      -- Inspect the complete physical resident, not just a glue or type
      -- projection. Both cases are exhaustive for Option full tile types.
      cases hcell : ambient.1 placement.position with
      | none =>
          -- VACANT: the original enabled placement remains enabled, since
          -- the full original source state survives in ambient.
          have htransport :
              S.CanAttach ambient placement.position placement.tile := by
            exact ⟨enabled.1,
              EnabledAt.mono enabled.2 hbeforeAmbient hcell⟩

          have hnextAmbient :
              Configuration.IsSubconfiguration
                (S.attachState before placement.position
                  placement.tile enabled).1
                (S.attachState ambient placement.position
                  placement.tile htransport).1 := by
            rw [S.attachState_val, S.attachState_val]
            exact Configuration.IsSubconfiguration.place
              hbeforeAmbient placement.position placement.tile

          have hnewCeiling :
              Configuration.IsSubconfiguration
                (S.attachState ambient placement.position
                  placement.tile htransport).1 ceiling := by
            rw [S.attachState_val]
            exact Configuration.place_le_of_le_of_value
              hambientCeiling placement.position placement.tile hceilingCell

          obtain ⟨delta, hremaining, hfinishDelta, hdeltaCeiling⟩ :=
            ih (S.attachState ambient placement.position
                  placement.tile htransport)
              hnextAmbient hnewCeiling hfinishCeiling
          refine ⟨delta, ?_, hfinishDelta, hdeltaCeiling⟩
          exact
            (Relation.ReflTransGen.single
              (S.canAttach_oneStep ambient placement.position
                placement.tile htransport)).trans hremaining

      | some old =>
          -- OCCUPIED: the ceiling fixes the complete tile identity. A
          -- different resident is impossible, so this event is a SKIP,
          -- never an overwritten tile and never a fictitious OneStep.
          have holdCeiling :
              ceiling placement.position = some old :=
            hambientCeiling placement.position old hcell
          have hsameType : old = placement.tile :=
            Configuration.value_unique holdCeiling hceilingCell
          have hcurrentTile :
              ambient.1 placement.position = some placement.tile := by
            simpa only [hsameType] using hcell

          have hnextAmbient :
              Configuration.IsSubconfiguration
                (S.attachState before placement.position
                  placement.tile enabled).1 ambient.1 := by
            rw [S.attachState_val]
            exact Configuration.place_le_of_le_of_value
              hbeforeAmbient placement.position placement.tile hcurrentTile

          -- No step is charged for this equal-resident skip.
          exact ih ambient hnextAmbient
            hambientCeiling hfinishCeiling


end MW17

#print axioms MW17.finite_history_replay_below

end

/- Original source header (imports hoisted):
import lemmas.Alive
import lemmas.CeilingReplay
import Definitions.Def_Tile_ATAM_Ancestry_r3
import Definitions.Def_Tile_ATAM_Replay_r3
-/
/- Source module: lemmas.BFreeWitness -/
section
set_option autoImplicit false


/-!
Original-source finite B-free witness reconstruction iff.
All positions, original tile types and positive original ports are retained.
No new ATAM semantics, axioms, sorry, admit, unsafe or code execution.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe v
variable {Label : Type v} [DecidableEq Label]

private def bFreeCeiling (S : System 2 Label)
    (gamma : S.State) (B : Finset Pos) :
    RawAssembly 2 (GluePort Label) :=
  fun p => if p ∈ B then none else gamma.1 p

private theorem bFreeCeiling_le_gamma
    (S : System 2 Label) (gamma : S.State) (B : Finset Pos) :
    Configuration.IsSubconfiguration
      (bFreeCeiling S gamma B) gamma.1 := by
  intro p t ht
  by_cases hb : p ∈ B
  · simp [bFreeCeiling, hb] at ht
  · simpa [bFreeCeiling, hb] using ht

private theorem seed_le_bFreeCeiling
    (S : System 2 Label) (gamma : S.State) (B : Finset Pos)
    (hgamma : S.FiniteProduces S.seedState gamma)
    (havoid : ∀ p ∈ B, S.seed p = none) :
    Configuration.IsSubconfiguration S.seedState.1
      (bFreeCeiling S gamma B) := by
  have hs := hgamma.isSubconfiguration S
  intro p t hp
  have hnot : p ∉ B := by
    intro hb
    have hn := havoid p hb
    change S.seed p = some t at hp
    rw [hn] at hp
    cases hp
  simpa [bFreeCeiling, hnot] using hs p t hp

private def BFreeEdge
    (S : System 2 Label) (gamma : S.State) (B : Finset Pos) :
    Pos → Pos → Prop :=
  Geometry.RestrictedEdge
    (Bonded S.glue.interactionLaw gamma.1)
    (bFreeCeiling S gamma B).support

def BFreeSeedReachable
    (S : System 2 Label) (gamma : S.State) (B : Finset Pos)
    (p : Pos) : Prop :=
  ∃ root, root ∈ S.seed.support ∧
    Relation.ReflTransGen (BFreeEdge S gamma B) root p

private theorem ceiling_value_of_support
    (S : System 2 Label) (gamma : S.State) (B : Finset Pos)
    {p : Pos} (hp : p ∈ (bFreeCeiling S gamma B).support) :
    ∃ t, bFreeCeiling S gamma B p = some t := by
  cases h : bFreeCeiling S gamma B p with
  | none =>
      have hn : bFreeCeiling S gamma B p ≠ none := hp
      exact (hn h).elim
  | some t => exact ⟨t, rfl⟩

/-- Realize an actual B-free positive graph walk as a finite original
source production. Every graph step is a real matching original face
pair. Vacant targets attach; equal occupied targets are skipped. -/
private theorem realize_BFree_walk
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (gamma : S.State) (B : Finset Pos)
    (hgamma : S.FiniteProduces S.seedState gamma)
    (havoid : ∀ p ∈ B, S.seed p = none)
    (root p : Pos)
    (hroot : root ∈ S.seed.support)
    (hwalk : Relation.ReflTransGen (BFreeEdge S gamma B)
      root p) :
    ∃ kappa : S.State,
      S.FiniteProduces S.seedState kappa ∧
      Configuration.IsSubconfiguration kappa.1
        (bFreeCeiling S gamma B) ∧
      kappa.1 p = bFreeCeiling S gamma B p ∧
      p ∈ (bFreeCeiling S gamma B).support := by
  have hseed :=
    seed_le_bFreeCeiling S gamma B hgamma havoid
  induction hwalk with
  | refl =>
      cases hr : S.seed root with
      | none =>
          have hs : S.seed root ≠ none := hroot
          exact (hs hr).elim
      | some t =>
          have hc : bFreeCeiling S gamma B root = some t :=
            hseed root t hr
          refine ⟨S.seedState, S.seed_finitelyProduces_self,
            hseed, ?_, ?_⟩
          · change S.seed root = bFreeCeiling S gamma B root
            rw [hr, hc]
          · change bFreeCeiling S gamma B root ≠ none
            rw [hc]
            simp
  | @tail x y hprefix hedge ih =>
      obtain ⟨kappa, hrun, hkceil, hxEq, _⟩ := ih
      obtain ⟨tx, hcx⟩ :=
        ceiling_value_of_support S gamma B hedge.1
      obtain ⟨ty, hcy⟩ :=
        ceiling_value_of_support S gamma B hedge.2.1
      have hparent : kappa.1 x = some tx := by
        rw [hxEq, hcx]
      have hgammax : gamma.1 x = some tx :=
        (bFreeCeiling_le_gamma S gamma B) x tx hcx
      have hgammay : gamma.1 y = some ty :=
        (bFreeCeiling_le_gamma S gamma B) y ty hcy
      have hpositive :
          PositiveRouteStep S.glue.interactionLaw
            (x, tx) (y, ty) :=
        PositiveRouteStep.of_bonded hgammax hgammay
          hedge.2.2
      cases hy : kappa.1 y with
      | none =>
          have hinventory : ty ∈ S.tileSet :=
            gamma.2.1 y ty hgammay
          have hattach : S.CanAttach kappa y ty :=
            System.CanAttach.of_positiveRouteStep
              S htemp kappa (parent := (x, tx)) (child := (y, ty))
                hparent hinventory hy hpositive
          let next := S.attachState kappa y ty hattach
          have hone : S.OneStep kappa next :=
            S.canAttach_oneStep kappa y ty hattach
          have hnextCeil :
              Configuration.IsSubconfiguration next.1
                (bFreeCeiling S gamma B) := by
            rw [S.attachState_val]
            exact Configuration.place_le_of_le_of_value
              hkceil y ty hcy
          refine ⟨next, hrun.tail hone, hnextCeil, ?_,
            hedge.2.1⟩
          change (S.attachState kappa y ty hattach).1 y =
            bFreeCeiling S gamma B y
          rw [S.attachState_val, Configuration.place_same, hcy]
      | some old =>
          have hco : bFreeCeiling S gamma B y = some old :=
            hkceil y old hy
          have heq : old = ty :=
            Configuration.value_unique hco hcy
          refine ⟨kappa, hrun, hkceil, ?_, hedge.2.1⟩
          rw [hy, heq, hcy]

/-- Finite simultaneously installed full-typed witnesses, with no
pre-supplied witness productions. Paths are extracted from reachability. -/
theorem finite_BFree_witness_core
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (gamma : S.State) (B : Finset Pos)
    (hgamma : S.FiniteProduces S.seedState gamma)
    (havoid : ∀ p ∈ B, S.seed p = none)
    (targets : List (PTile Label))
    (htyped : ∀ w ∈ targets, gamma.1 w.1 = some w.2)
    (hreaches : ∀ w ∈ targets,
      BFreeSeedReachable S gamma B w.1) :
    ∃ kappa : S.State,
      S.FiniteProduces S.seedState kappa ∧
      Configuration.IsSubconfiguration kappa.1
        (bFreeCeiling S gamma B) ∧
      ∀ w ∈ targets, kappa.1 w.1 = some w.2 := by
  have hseed :=
    seed_le_bFreeCeiling S gamma B hgamma havoid
  induction targets with
  | nil =>
      refine ⟨S.seedState, S.seed_finitelyProduces_self,
        hseed, ?_⟩
      intro w hw
      simp at hw
  | cons w rest ih =>
      have htypedRest : ∀ z ∈ rest,
          gamma.1 z.1 = some z.2 := by
        intro z hz
        exact htyped z (List.mem_cons_of_mem w hz)
      have hreachRest : ∀ z ∈ rest,
          BFreeSeedReachable S gamma B z.1 := by
        intro z hz
        exact hreaches z (List.mem_cons_of_mem w hz)
      obtain ⟨kappa, hk, hkceil, hretained⟩ :=
        ih htypedRest hreachRest
      obtain ⟨root, hroot, hpath⟩ :=
        hreaches w (by simp)
      obtain ⟨routeState, hroute, hrouteCeil, hrouteEq,
          hrouteSupport⟩ :=
        realize_BFree_walk S htemp gamma B hgamma
          havoid root w.1 hroot hpath
      obtain ⟨value, hcv⟩ :=
        ceiling_value_of_support S gamma B hrouteSupport
      have hgv : gamma.1 w.1 = some value :=
        (bFreeCeiling_le_gamma S gamma B) w.1 value hcv
      have hvalue : value = w.2 :=
        Configuration.value_unique hgv (htyped w (by simp))
      have hceilW : bFreeCeiling S gamma B w.1 =
          some w.2 := by
        simpa [hvalue] using hcv
      have hrouteW : routeState.1 w.1 = some w.2 := by
        rw [hrouteEq]
        exact hceilW
      obtain ⟨placements, history⟩ :=
        System.PlacementRun.exists_of_finiteProduces S hroute
      obtain ⟨merged, hmerged, hrouteMerged, hmergedCeil⟩ :=
        finite_history_replay_below S
          (bFreeCeiling S gamma B) history
          kappa (hk.isSubconfiguration S) hkceil hrouteCeil
      refine ⟨merged, hk.trans hmerged, hmergedCeil, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with heq | hmem
      · subst z
        exact hrouteMerged w.1 w.2 hrouteW
      · exact (hmerged.isSubconfiguration S) z.1 z.2
          (hretained z hmem)

/-- True finite source-birth ancestry is necessary inside the very
same gamma induced graph; no assertion about external histories. -/
theorem BFree_reachable_of_reconstructed
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (gamma : S.State) (B : Finset Pos)
    (kappa : S.State)
    (hk : S.FiniteProduces S.seedState kappa)
    (hkceil : Configuration.IsSubconfiguration kappa.1
      (bFreeCeiling S gamma B))
    {p : Pos} (hp : p ∈ kappa.1.support) :
    BFreeSeedReachable S gamma B p := by
  obtain ⟨root, hroot, hpath⟩ :=
    (hk.seedBondReachable S htemp) hp
  have hkgamma :
      Configuration.IsSubconfiguration kappa.1 gamma.1 :=
    hkceil.trans (bFreeCeiling_le_gamma S gamma B)
  have hrel :
      Geometry.RestrictedEdge
        (Bonded S.glue.interactionLaw kappa.1)
        kappa.1.support ≤
      BFreeEdge S gamma B := by
    intro x y hxy
    have hm :=
      restrictedBonded_mono (law := S.glue.interactionLaw)
        hkgamma x y hxy
    exact ⟨hkceil.support_mono hxy.1,
      hkceil.support_mono hxy.2.1, hm.2.2⟩
  exact ⟨root, hroot, Relation.ReflTransGen.mono hrel hpath⟩

/-- Exact graph-cut iff for finitely many actual complete-type terminals. -/
theorem BFree_witness_reconstruction_iff
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (gamma : S.State) (B : Finset Pos)
    (hgamma : S.FiniteProduces S.seedState gamma)
    (havoid : ∀ p ∈ B, S.seed p = none)
    (targets : List (PTile Label))
    (htyped : ∀ w ∈ targets, gamma.1 w.1 = some w.2) :
    (∃ kappa : S.State,
      S.FiniteProduces S.seedState kappa ∧
      Configuration.IsSubconfiguration kappa.1
        (bFreeCeiling S gamma B) ∧
      ∀ w ∈ targets, kappa.1 w.1 = some w.2)
    ↔
    (∀ w ∈ targets,
      BFreeSeedReachable S gamma B w.1) := by
  constructor
  · rintro ⟨kappa, hk, hkceil, hwitness⟩ w hw
    have ht := hwitness w hw
    have hs : w.1 ∈ kappa.1.support := by
      change kappa.1 w.1 ≠ none
      rw [ht]
      simp
    exact BFree_reachable_of_reconstructed
      S htemp gamma B kappa hk hkceil hs
  · intro hreaches
    exact finite_BFree_witness_core S htemp gamma B
      hgamma havoid targets htyped hreaches

end MW17

#print axioms MW17.finite_BFree_witness_core
#print axioms MW17.BFree_reachable_of_reconstructed
#print axioms MW17.BFree_witness_reconstruction_iff

end

/- Original source header (imports hoisted):
import lemmas.M2Core
-/
/- Source module: lemmas.AmbientReplay -/
section
set_option autoImplicit false


/-!
# Ambient replay with equal-resident skips and the first unlike old resident

This is conditional *source mechanics*, not a construction of the central
MW17 blocker.  The entire existing legal ambient state beta is retained.

Given an actual full-typed positive route parent :: tail, a present parent,
inventory membership for all requested tail tiles, temperature one, and
NoDup of ALL positions of parent :: tail, consume the maximal accepted of tail:

* vacant requested position: one genuine temperature-one source birth;
* occupied by the requested complete type: an equal old-resident skip;
* occupied by a different complete type: stop, without overwriting.

The first unlike stopper is shown to have existed in the ORIGINAL beta,
not to have been introduced by an earlier replay step.  The exact result
is MW17.grow beta.1 accepted: its equal writes only express identical raw
values and do NOT claim that a skip was a legal placement step.

No source simulator, whole seed, target, R, N, m, Core, or Alive quantifier
is changed here.  In particular this result alone gives no P-blocker.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe v

variable {Label : Type v} [DecidableEq Label]

/-- A write of the very same complete tile type is a pointwise identity.
    This is a RAW configuration equation, not a one-cell source birth. -/
theorem ambient_place_equal
    (c : RawAssembly 2 (GluePort Label)) (node : PTile Label)
    (hvalue : c node.1 = some node.2) :
    c.place node.1 node.2 = c := by
  funext p
  by_cases hp : p = node.1
  · subst p
    rw [Configuration.place_same, hvalue]
  · exact Configuration.place_of_ne c node.2 hp

variable (S : System 2 Label)

/-- Replay a maximal route accepted into an arbitrary current legal state.

The tail is split at its first request with an unlike old resident.
Every accepted request is realized in the returned state.  If there is a
stopping request, its unlike tile was already present in the INITIAL beta.

No all-tail-vacancy hypothesis is assumed.  No new tile is placed at an
occupied cell.  All branch decisions inspect complete tile types.
-/
theorem ambient_replay_until_unlike
    (htemp : S.TemperatureOne)
    (beta : S.State)
    (parent : PTile Label) (tail : List (PTile Label))
    (hparent : beta.1 parent.1 = some parent.2)
    (hchain : PositiveLabeledPath S.glue.interactionLaw parent tail)
    (hunique : ((parent :: tail).map Prod.fst).Nodup)
    (hinventory : ∀ node ∈ tail, node.2 ∈ S.tileSet) :
    ∃ (accepted suffix : List (PTile Label)) (before : S.State),
      tail = accepted ++ suffix ∧
      S.FiniteProduces beta before ∧
      before.1 = grow beta.1 accepted ∧
      (∀ node ∈ accepted, before.1 node.1 = some node.2) ∧
      (suffix = [] ∨
        ∃ (bad : PTile Label) (rest : List (PTile Label))
          (old : TileType 2 (GluePort Label)),
          suffix = bad :: rest ∧
          before.1 bad.1 = some old ∧
          beta.1 bad.1 = some old ∧
          old ≠ bad.2) := by
  induction tail generalizing beta parent with
  | nil =>
      refine ⟨[], [], beta, by simp, Relation.ReflTransGen.refl,
        rfl, ?_, Or.inl rfl⟩
      simp
  | cons child rest ih =>
      cases hchain with
      | cons hroute hrest =>
          -- Position simplicity of the ENTIRE parent :: tail is preserved
          -- for the recursive child :: rest route.
          have hnodupTail : ((child :: rest).map Prod.fst).Nodup := by
            have hfull :
                (parent.1 :: (child :: rest).map Prod.fst).Nodup := by
              simpa only [List.map_cons] using hunique
            exact (List.nodup_cons.mp hfull).2
          have hchildNotRest : child.1 ∉ rest.map Prod.fst := by
            have hcons :
                (child.1 :: rest.map Prod.fst).Nodup := by
              simpa only [List.map_cons] using hnodupTail
            exact (List.nodup_cons.mp hcons).1
          have hchildInv : child.2 ∈ S.tileSet :=
            hinventory child (by simp)
          have hrestInv : ∀ node ∈ rest, node.2 ∈ S.tileSet := by
            intro node hnode
            exact hinventory node (List.mem_cons_of_mem child hnode)
          cases hcell : beta.1 child.1 with
          | none =>
              -- A genuinely vacant request: the actual parent has
              -- its complete type, the actual oriented bond is positive,
              -- and the new tile belongs to the unchanged inventory.
              have hattach : S.CanAttach beta child.1 child.2 :=
                System.CanAttach.of_positiveRouteStep S htemp beta
                  hparent hchildInv hcell hroute
              let next : S.State :=
                S.attachState beta child.1 child.2 hattach
              have hstep : S.OneStep beta next :=
                S.canAttach_oneStep beta child.1 child.2 hattach
              have hnextAt :
                  next.1 child.1 = some child.2 := by
                rw [show next.1 = beta.1.place child.1 child.2 from
                  S.attachState_val beta child.1 child.2 hattach]
                exact Configuration.place_same beta.1 child.1 child.2
              obtain ⟨accepted, suffix, before, hsplit,
                  hproduce, hraw, hplaced, hstop⟩ :=
                ih next child hnextAt hrest hnodupTail hrestInv
              refine ⟨child :: accepted, suffix, before, ?_, ?_, ?_, ?_, ?_⟩
              · simpa [hsplit]
              · exact (Relation.ReflTransGen.single hstep).trans hproduce
              · calc
                  before.1 = grow next.1 accepted := hraw
                  _ = grow (beta.1.place child.1 child.2) accepted := by
                    rw [show next.1 = beta.1.place child.1 child.2 from
                      S.attachState_val beta child.1 child.2 hattach]
                  _ = grow beta.1 (child :: accepted) := rfl
              · intro node hnode
                rcases List.mem_cons.mp hnode with heq | hmem
                · subst node
                  exact (hproduce.isSubconfiguration S)
                    child.1 child.2 hnextAt
                · exact hplaced node hmem
              · rcases hstop with hdone |
                    ⟨bad, more, old, hsuffix, hbeforeOld,
                      hnextOld, hne⟩
                · exact Or.inl hdone
                · -- If recursion stops, the bad request belongs to
                  -- rest and cannot be the tile born at child.
                  have hbadRest : bad ∈ rest := by
                    rw [hsplit, hsuffix]
                    simp
                  have hbadNe : bad.1 ≠ child.1 := by
                    intro heq
                    exact hchildNotRest
                      (List.mem_map.mpr ⟨bad, hbadRest, heq⟩)
                  have hnextOff :
                      next.1 bad.1 = beta.1 bad.1 := by
                    rw [show next.1 = beta.1.place child.1 child.2 from
                      S.attachState_val beta child.1 child.2 hattach]
                    exact Configuration.place_of_ne
                      beta.1 child.2 hbadNe
                  have hbetaOld : beta.1 bad.1 = some old :=
                    hnextOff.symm.trans hnextOld
                  exact Or.inr
                    ⟨bad, more, old, hsuffix,
                      hbeforeOld, hbetaOld, hne⟩
          | some old =>
              by_cases hequal : old = child.2
              · -- The already occupied cell holds the EXACT requested
                -- complete type.  It is a skip, not a birth.
                have hchildAt :
                    beta.1 child.1 = some child.2 := by
                  simpa [hequal] using hcell
                have hskip :
                    beta.1.place child.1 child.2 = beta.1 :=
                  ambient_place_equal beta.1 child hchildAt
                obtain ⟨accepted, suffix, before, hsplit,
                    hproduce, hraw, hplaced, hstop⟩ :=
                  ih beta child hchildAt hrest hnodupTail hrestInv
                refine ⟨child :: accepted, suffix, before,
                  ?_, hproduce, ?_, ?_, hstop⟩
                · simpa [hsplit]
                · calc
                    before.1 = grow beta.1 accepted := hraw
                    _ = grow (beta.1.place child.1 child.2)
                        accepted := by rw [hskip]
                    _ = grow beta.1 (child :: accepted) := rfl
                · intro node hnode
                  rcases List.mem_cons.mp hnode with heq | hmem
                  · subst node
                    exact (hproduce.isSubconfiguration S)
                      child.1 child.2 hchildAt
                  · exact hplaced node hmem
              · -- FIRST unlike resident.  Do not place/overwrite.
                -- It is an occupant of the current beta itself.
                refine ⟨[], child :: rest, beta, by simp,
                  Relation.ReflTransGen.refl, rfl, ?_, Or.inr ?_⟩
                · simp
                · exact ⟨child, rest, old, rfl,
                    hcell, hcell, hequal⟩

/-- If every requested tile is compatible with the initial whole ambient
    state, the stop branch is impossible.  Equal residents are skipped,
    all missing tiles attach, and every original ambient value is preserved. -/
theorem ambient_replay_if_compatible
    (htemp : S.TemperatureOne)
    (beta : S.State)
    (parent : PTile Label) (tail : List (PTile Label))
    (hparent : beta.1 parent.1 = some parent.2)
    (hchain : PositiveLabeledPath S.glue.interactionLaw parent tail)
    (hunique : ((parent :: tail).map Prod.fst).Nodup)
    (hinventory : ∀ node ∈ tail, node.2 ∈ S.tileSet)
    (hcompatible : ∀ node ∈ tail, ∀ old,
      beta.1 node.1 = some old → old = node.2) :
    ∃ finish : S.State,
      S.FiniteProduces beta finish ∧
      finish.1 = grow beta.1 tail ∧
      (∀ node ∈ tail, finish.1 node.1 = some node.2) ∧
      Configuration.IsSubconfiguration beta.1 finish.1 ∧
      (∀ p, p ∉ tail.map Prod.fst →
        finish.1 p = beta.1 p) := by
  obtain ⟨accepted, suffix, before, hsplit, hproduce,
      hraw, hplaced, hstatus⟩ :=
    ambient_replay_until_unlike S htemp beta parent tail
      hparent hchain hunique hinventory
  have hdone : suffix = [] := by
    rcases hstatus with hnil |
        ⟨bad, more, old, hsuffix, _hbefore, hbetaOld, hne⟩
    · exact hnil
    · have hbadInTail : bad ∈ tail := by
        rw [hsplit, hsuffix]
        simp
      exact False.elim
        (hne (hcompatible bad hbadInTail old hbetaOld))
  have hfull : tail = accepted := by
    simpa [hdone] using hsplit
  refine ⟨before, hproduce, ?_, ?_,
    hproduce.isSubconfiguration S, ?_⟩
  · simpa [hfull] using hraw
  · intro node hnode
    exact hplaced node (by simpa [hfull] using hnode)
  · intro p hp
    rw [hraw]
    have hpPrefix : p ∉ accepted.map Prod.fst := by
      simpa [hfull] using hp
    exact grow_of_not_mem hpPrefix

end MW17

#print axioms MW17.ambient_place_equal
#print axioms MW17.ambient_replay_until_unlike
#print axioms MW17.ambient_replay_if_compatible

end

/- Original source header (imports hoisted):
import lemmas.BFreeWitness
import lemmas.AmbientReplay
-/
/- Source module: lemmas.WholeMismatchSeparator -/
section
set_option autoImplicit false


/-!
WholeMismatchSeparator: Whole unlike set of a genuine full-typed source escape word
is a collective seed-to-root separator in the COMPLETE original
positive binding graph of the original finite-produced gamma.

The source fence is explicitly universal over ALL seed-produced source
states. No extra semantics, modified seed, inventory, or glue law.

CoreBFreeWitnessR2 supplies genuine B-free source reconstruction.
AmbientReplayR2 supplies exact vacant births / equal complete-type skips.
These are previously remotely checked auxiliary imports; this
new file awaits its own remote kernel check.
-/

namespace MW17
namespace WholeMismatchSeparator

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe v
variable {Label : Type v} [DecidableEq Label]

/-- ALL unlike intersections of a fixed requested tail with the WHOLE
    initial gamma, including collisions later than the first stopping
    request. The test is equality of COMPLETE original tile types. -/
noncomputable def wholeUnlikePositions
    (S : System 2 Label) (gamma : S.State)
    (tail : List (PTile Label)) : Finset Pos := by
  classical
  exact
    (tail.toFinset.filter
      (fun w => ∃ old, gamma.1 w.1 = some old ∧ old ≠ w.2)).image Prod.fst

/-- Membership is exactly an old, different FULL-type resident
    at one of the actual requested tail positions. -/
theorem mem_wholeUnlikePositions_iff
    (S : System 2 Label) (gamma : S.State)
    (tail : List (PTile Label)) (p : Pos) :
    p ∈ wholeUnlikePositions S gamma tail ↔
      ∃ w ∈ tail, w.1 = p ∧
        ∃ old, gamma.1 p = some old ∧ old ≠ w.2 := by
  classical
  simp only [wholeUnlikePositions, Finset.mem_image,
    Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨w, ⟨hw, old, hvalue, hne⟩, rfl⟩
    exact ⟨w, hw, rfl, old, hvalue, hne⟩
  · rintro ⟨w, hw, rfl, old, hvalue, hne⟩
    exact ⟨w, ⟨hw, old, hvalue, hne⟩, rfl⟩

/-- Every B vertex really was occupied in the original whole gamma.
    Finiteness is structural: B is a Finset of an image of a finite list. -/
theorem wholeUnlike_old_resident
    (S : System 2 Label) (gamma : S.State)
    (tail : List (PTile Label)) {p : Pos}
    (hp : p ∈ wholeUnlikePositions S gamma tail) :
    ∃ old, gamma.1 p = some old := by
  obtain ⟨_, _, _, old, hvalue, _⟩ :=
    (mem_wholeUnlikePositions_iff S gamma tail p).mp hp
  exact ⟨old, hvalue⟩

theorem wholeUnlike_subset_gamma_support
    (S : System 2 Label) (gamma : S.State)
    (tail : List (PTile Label)) :
    ∀ p ∈ wholeUnlikePositions S gamma tail,
      p ∈ gamma.1.support := by
  intro p hp
  obtain ⟨old, hold⟩ :=
    wholeUnlike_old_resident S gamma tail hp
  change gamma.1 p ≠ none
  rw [hold]
  simp

/-- Because the parent-plus-tail physical footprint is simple, the
    advertised parent is NOT among requested positions, hence not in B.
    No assumption about disjointness between gamma and the tail. -/
theorem root_not_mem_wholeUnlike
    (S : System 2 Label) (gamma : S.State)
    (root : PTile Label) (tail : List (PTile Label))
    (hnodup : ((root :: tail).map Prod.fst).Nodup) :
    root.1 ∉ wholeUnlikePositions S gamma tail := by
  have hhead : (root.1 :: tail.map Prod.fst).Nodup := by
    simpa only [List.map_cons] using hnodup
  have hnot : root.1 ∉ tail.map Prod.fst :=
    (List.nodup_cons.mp hhead).1
  intro hbad
  obtain ⟨w, hw, hpos, _, _, _⟩ :=
    (mem_wholeUnlikePositions_iff S gamma tail root.1).mp hbad
  exact hnot (List.mem_map.mpr ⟨w, hw, hpos⟩)

/-- A stronger convenient source-level condition (every requested cell
    seed-vacant) implies that ALL B sites avoid the ENTIRE original seed.
    The main separator below needs only the weaker B-specific property. -/
theorem wholeUnlike_seed_avoid_of_tail_seed_fresh
    (S : System 2 Label) (gamma : S.State)
    (tail : List (PTile Label))
    (hseedFresh : ∀ w ∈ tail, S.seed w.1 = none) :
    ∀ p ∈ wholeUnlikePositions S gamma tail,
      S.seed p = none := by
  intro p hp
  obtain ⟨w, hw, hpos, _, _, _⟩ :=
    (mem_wholeUnlikePositions_iff S gamma tail p).mp hp
  rw [← hpos]
  exact hseedFresh w hw

/-- Adding a full-type old mismatch at a known tail request inserts that
    position into the ENTIRE mismatch set. This is used contrapositively
    against the B-free reconstructed source state. -/
theorem mem_wholeUnlike_of_old_ne
    (S : System 2 Label) (gamma : S.State)
    (tail : List (PTile Label))
    (w : PTile Label) (hw : w ∈ tail)
    (old : TileType 2 (GluePort Label))
    (hold : gamma.1 w.1 = some old)
    (hne : old ≠ w.2) :
    w.1 ∈ wholeUnlikePositions S gamma tail :=
  (mem_wholeUnlikePositions_iff S gamma tail w.1).mpr
    ⟨w, hw, rfl, old, hold, hne⟩

/-- The COMPLETE original positive-bond graph on gamma, with precisely
    the entire unlike set removed, does not connect any old seed tile to
    the fixed true full-typed root of a positive fence-escaping tail.

The global fence quantifies over EVERY source-producible state, not just
gamma. Its proof from the unchanged Core is a separate APPLICATION.
There is no assumption of nonreachability and no assumption that
individual B vertices are articulation points. -/
theorem whole_unlike_separates_escape_root
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (gamma : S.State)
    (hgamma : S.FiniteProduces S.seedState gamma)
    (root : PTile Label) (tail : List (PTile Label))
    (hroot : gamma.1 root.1 = some root.2)
    (hchain : PositiveLabeledPath
      S.glue.interactionLaw root tail)
    (hnodup : ((root :: tail).map Prod.fst).Nodup)
    (hinventory : ∀ w ∈ tail, w.2 ∈ S.tileSet)
    (M : ℤ)
    (hsourceFence :
      ∀ state : S.State, S.Producible state →
        ∀ p : Pos, state.1 p ≠ none → p 0 ≤ M)
    (hescape : ∃ endpoint ∈ tail, M < endpoint.1 0)
    (hseedAvoid :
      ∀ p ∈ wholeUnlikePositions S gamma tail,
        S.seed p = none) :
    root.1 ∉ wholeUnlikePositions S gamma tail ∧
      ¬ BFreeSeedReachable S gamma
        (wholeUnlikePositions S gamma tail) root.1 := by
  constructor
  · exact root_not_mem_wholeUnlike S gamma root tail hnodup
  · intro hreach
    have htyped :
        ∀ w ∈ ([root] : List (PTile Label)),
          gamma.1 w.1 = some w.2 := by
      intro w hw
      have heq : w = root := by simpa using hw
      subst w
      exact hroot
    have hreaches :
        ∀ w ∈ ([root] : List (PTile Label)),
          BFreeSeedReachable S gamma
            (wholeUnlikePositions S gamma tail) w.1 := by
      intro w hw
      have heq : w = root := by simpa using hw
      subst w
      exact hreach

    -- Actual finite source reconstruction FROM THE ENTIRE ORIGINAL SEED,
    -- retaining the specified old full-typed root, and avoiding ALL B.
    obtain ⟨kappa, hkappa, hkceil, htargets⟩ :=
      finite_BFree_witness_core S htemp gamma
        (wholeUnlikePositions S gamma tail)
        hgamma hseedAvoid [root] htyped hreaches
    have hkroot : kappa.1 root.1 = some root.2 :=
      htargets root (by simp)

    -- Crucial all-request compatibility argument. The imported B-free
    -- ceiling is a private implementation detail of CoreBFreeWitnessR2.
    -- We use its DEFINITIONAL raw value (if position belongs to B, none,
    -- otherwise original gamma value), not a new source model.
    have hcompatible :
        ∀ w ∈ tail, ∀ old,
          kappa.1 w.1 = some old → old = w.2 := by
      intro w hw old hcurrent
      have hceiling := hkceil w.1 old hcurrent
      change
        (if w.1 ∈ wholeUnlikePositions S gamma tail
          then none else gamma.1 w.1) = some old at hceiling
      by_cases hbad : w.1 ∈ wholeUnlikePositions S gamma tail
      · simp [hbad] at hceiling
      · have hgammaVal : gamma.1 w.1 = some old := by
          simpa only [if_neg hbad] using hceiling
        by_contra hne
        exact hbad
          (mem_wholeUnlike_of_old_ne S gamma tail
            w hw old hgammaVal hne)

    -- Real legal one-bond vacant births + exact complete-type skips.
    -- The simple footprint includes the ACTUAL ROOT, not an imagined
    -- predecessor in the B-free reconstructed assembly.
    obtain ⟨finish, hrun, _hraw, hplaced, _, _⟩ :=
      ambient_replay_if_compatible S htemp kappa root tail
        hkroot hchain hnodup hinventory hcompatible
    have hfromWholeSeed : S.FiniteProduces S.seedState finish :=
      hkappa.trans hrun
    have hfinishProd : S.Producible finish :=
      Or.inl hfromWholeSeed

    obtain ⟨endpoint, hendpoint, hxOutside⟩ := hescape
    have hendpointValue : finish.1 endpoint.1 = some endpoint.2 :=
      hplaced endpoint hendpoint
    have hendpointOcc : finish.1 endpoint.1 ≠ none := by
      rw [hendpointValue]
      simp

    -- This forbidden occupied physical source position is a REAL
    -- produced resident. The global source fence rules it out.
    have hinside :=
      hsourceFence finish hfinishProd endpoint.1 hendpointOcc
    exact (not_le_of_gt hxOutside) hinside

/-- Same collective separator with NO independently supplied B-specific
    seed freshness: every requested tail site is absent from the WHOLE
    original seed, so the exact required B-seed exclusion follows. -/
theorem whole_unlike_separates_escape_root_of_seed_fresh
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (gamma : S.State)
    (hgamma : S.FiniteProduces S.seedState gamma)
    (root : PTile Label) (tail : List (PTile Label))
    (hroot : gamma.1 root.1 = some root.2)
    (hchain : PositiveLabeledPath
      S.glue.interactionLaw root tail)
    (hnodup : ((root :: tail).map Prod.fst).Nodup)
    (hinventory : ∀ w ∈ tail, w.2 ∈ S.tileSet)
    (M : ℤ)
    (hsourceFence :
      ∀ state : S.State, S.Producible state →
        ∀ p : Pos, state.1 p ≠ none → p 0 ≤ M)
    (hescape : ∃ endpoint ∈ tail, M < endpoint.1 0)
    (hseedFresh : ∀ w ∈ tail, S.seed w.1 = none) :
    root.1 ∉ wholeUnlikePositions S gamma tail ∧
      ¬ BFreeSeedReachable S gamma
        (wholeUnlikePositions S gamma tail) root.1 := by
  exact whole_unlike_separates_escape_root S htemp gamma hgamma
    root tail hroot hchain hnodup hinventory
    M hsourceFence hescape
    (wholeUnlike_seed_avoid_of_tail_seed_fresh
      S gamma tail hseedFresh)

end WholeMismatchSeparator
end MW17

#print axioms MW17.WholeMismatchSeparator.mem_wholeUnlikePositions_iff
#print axioms MW17.WholeMismatchSeparator.wholeUnlike_old_resident
#print axioms MW17.WholeMismatchSeparator.wholeUnlike_subset_gamma_support
#print axioms MW17.WholeMismatchSeparator.root_not_mem_wholeUnlike
#print axioms MW17.WholeMismatchSeparator.wholeUnlike_seed_avoid_of_tail_seed_fresh
#print axioms MW17.WholeMismatchSeparator.mem_wholeUnlike_of_old_ne
#print axioms MW17.WholeMismatchSeparator.whole_unlike_separates_escape_root
#print axioms MW17.WholeMismatchSeparator.whole_unlike_separates_escape_root_of_seed_fresh

end

/- Original source header (imports hoisted):
import lemmas.WholeMismatchSeparator
import lemmas.M2Core
-/
/- Source module: lemmas.UniversalEastFence -/
section
set_option autoImplicit false


/-!
UniversalEastFence. The GLOBAL physical east fence from the UNCHANGED all-state Core.

Every target-occupied cell in T_N has x <= N+1, including
the unbounded vertical arm. Every occupied source macroblock is
origin-pinned or within ONE full-grid face of an occupied
represented target macroblock. Euclidean block coordinates convert
the macroblock x <= N+2 into physical x < (N+3)*m.

No terminality, special seed, horizontal/vertical Alive, modified
glue law, or restricted inventory is used in this fence lemma.
The final applications use the remote-verified WholeMismatchSeparator separator.
-/

namespace MW17
namespace UniversalEastFence

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v
variable {Label : Type v} [DecidableEq Label]

/-- ALL occupied target cells of the original flipped L have x <= N+1.
    Its vertical arm is infinite, but its horizontal projection is not. -/
theorem flippedL_lpos_x_le (N n : ℕ) :
    (FlippedL.lpos N n) 0 <= (N : ℤ) + 1 := by
  rcases FlippedL.lpos_coords N n with
      ⟨hn, hx, _⟩ | ⟨_, hx, _⟩
  · rw [hx]
    omega
  · rw [hx]

/-- Macroblock form of the UNIVERSAL source east bound. This is for an
    arbitrary ACTUALLY producible source state, not just one chosen gamma.

    The origin-only clean disjunct is handled first; for a nonorigin
    block, all four original physical face directions are handled.
    In particular this does not widen one-face fuzz to diagonal fuzz. -/
theorem core_occupied_block_x_le
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (st : S.State) (hst : S.Producible st)
    (p : Pos) (hp : st.1 p ≠ none) :
    blockIndex m p 0 <= (N : ℤ) + 2 := by
  have hoccupied :
      OccupiedBlock m st.1 (blockIndex m p) :=
    (occupiedBlock_iff_exists_physical st.1 _).mpr
      ⟨p, (mem_cells_iff m _ p).mpr rfl, hp⟩
  by_cases hzero : blockIndex m p = Position.origin
  · -- Original origin-pinned clean case, valid for negative coordinates.
    rw [hzero]
    simp only [Position.origin_apply]
    omega
  · -- Full-grid ONE-face-neighbor case, in this SAME state st.
    obtain ⟨q, hq, hface⟩ :=
      MapsCleanlyTo.nearRepresented_of_occupiedBlock
        (hcore.clean st hst) hzero hoccupied
    rw [SliceEmbedding.sameDimension_embed] at hface
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hq
    obtain ⟨n, hn⟩ :=
      img_lpos hcore hst (q := q) (t := t) (by simpa using ht)
    have htargetX : q 0 <= (N : ℤ) + 1 := by
      rw [hn]
      exact flippedL_lpos_x_le N n
    rcases hface with heq | ⟨e, he⟩
    · rw [heq]
      omega
    · have h0 := congrFun he (0 : Fin 2)
      simp only [Position.translate_apply] at h0
      rcases dir_cases e with rfl | rfl | rfl | rfl <;>
        simp only [east_step_zero, west_step_zero,
          north_step_zero, south_step_zero] at h0 <;>
        omega

/-- Exact GLOBAL physical east fence for all source-producible states.
    This is the input required by the already kernel-passed WholeMismatchSeparator primitive.

    In contrast with a terminal-only assertion, the source state st is
    an arbitrary element of S.Producible, including omega states. -/
theorem core_universal_physical_east_fence
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N)) :
    ∀ st : S.State, S.Producible st →
      ∀ p : Pos, st.1 p ≠ none →
        p 0 <= ((N : ℤ) + 3) * scaleInt m - 1 := by
  intro st hst p hp
  have hb :
      blockIndex m p 0 <= (N : ℤ) + 2 :=
    core_occupied_block_x_le S N m R hcore st hst p hp
  have hphysical :
      p 0 < scaleInt m * (blockIndex m p 0 + 1) :=
    (coordinate_bounds_of_blockIndex_eq m p (0 : Fin 2)
      (blockIndex m p 0) rfl).2
  have hblockPlus :
      blockIndex m p 0 + 1 <= (N : ℤ) + 3 := by omega
  have hscaled :
      scaleInt m * (blockIndex m p 0 + 1) <=
        scaleInt m * ((N : ℤ) + 3) :=
    mul_le_mul_of_nonneg_left hblockPlus
      (le_of_lt (scaleInt_pos m))
  have hx : p 0 < ((N : ℤ) + 3) * scaleInt m := by
    calc
      p 0 < scaleInt m * (blockIndex m p 0 + 1) := hphysical
      _ <= scaleInt m * ((N : ℤ) + 3) := hscaled
      _ = ((N : ℤ) + 3) * scaleInt m := mul_comm _ _
  omega

/-- The remote-passed FULL unlike-set separator, with its previously
    EXPLICIT universal source-fence hypothesis now fully discharged
    from the original ProductionCore. The seed-vacancy premise below
    concerns ALL mismatch positions in the WHOLE original seed.

    Root exclusion from B is proved by WholeMismatchSeparator from path NoDup,
    not assumed here. No nonreachability hypothesis is passed in. -/
theorem core_whole_unlike_separates_escape_root
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (htemp : S.TemperatureOne)
    (gamma : S.State)
    (hgamma : S.FiniteProduces S.seedState gamma)
    (root : PTile Label) (tail : List (PTile Label))
    (hroot : gamma.1 root.1 = some root.2)
    (hchain : PositiveLabeledPath
      S.glue.interactionLaw root tail)
    (hnodup : ((root :: tail).map Prod.fst).Nodup)
    (hinventory : ∀ w ∈ tail, w.2 ∈ S.tileSet)
    (hescape :
      ∃ endpoint ∈ tail,
        ((N : ℤ) + 3) * scaleInt m - 1 < endpoint.1 0)
    (hseedAvoid :
      ∀ p ∈ WholeMismatchSeparator.wholeUnlikePositions S gamma tail,
        S.seed p = none) :
    root.1 ∉ WholeMismatchSeparator.wholeUnlikePositions S gamma tail ∧
      ¬ BFreeSeedReachable S gamma
        (WholeMismatchSeparator.wholeUnlikePositions S gamma tail) root.1 := by
  exact WholeMismatchSeparator.whole_unlike_separates_escape_root
    S htemp gamma hgamma root tail
    hroot hchain hnodup hinventory
    (((N : ℤ) + 3) * scaleInt m - 1)
    (core_universal_physical_east_fence S N m R hcore)
    hescape hseedAvoid

/-- Same CORE-DERIVED separator when EVERY requested tail position
    is seed-vacant. This suffices to establish whole-seed avoidance
    of the FINITE set of ALL unlike old intersections.

    This is the natural interface for the actual first-cut translated
    suffix (Q2515/Q2536); no caller-supplied source fence is used. -/
theorem core_whole_unlike_separates_escape_root_of_seed_fresh
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (htemp : S.TemperatureOne)
    (gamma : S.State)
    (hgamma : S.FiniteProduces S.seedState gamma)
    (root : PTile Label) (tail : List (PTile Label))
    (hroot : gamma.1 root.1 = some root.2)
    (hchain : PositiveLabeledPath
      S.glue.interactionLaw root tail)
    (hnodup : ((root :: tail).map Prod.fst).Nodup)
    (hinventory : ∀ w ∈ tail, w.2 ∈ S.tileSet)
    (hescape :
      ∃ endpoint ∈ tail,
        ((N : ℤ) + 3) * scaleInt m - 1 < endpoint.1 0)
    (hseedFresh : ∀ w ∈ tail, S.seed w.1 = none) :
    root.1 ∉ WholeMismatchSeparator.wholeUnlikePositions S gamma tail ∧
      ¬ BFreeSeedReachable S gamma
        (WholeMismatchSeparator.wholeUnlikePositions S gamma tail) root.1 := by
  exact WholeMismatchSeparator.whole_unlike_separates_escape_root_of_seed_fresh
    S htemp gamma hgamma root tail
    hroot hchain hnodup hinventory
    (((N : ℤ) + 3) * scaleInt m - 1)
    (core_universal_physical_east_fence S N m R hcore)
    hescape hseedFresh

end UniversalEastFence
end MW17

#print axioms MW17.UniversalEastFence.flippedL_lpos_x_le
#print axioms MW17.UniversalEastFence.core_occupied_block_x_le
#print axioms MW17.UniversalEastFence.core_universal_physical_east_fence
#print axioms MW17.UniversalEastFence.core_whole_unlike_separates_escape_root
#print axioms MW17.UniversalEastFence.core_whole_unlike_separates_escape_root_of_seed_fresh

end

/- Original source header (imports hoisted):
import lemmas.UniversalEastFence
import lemmas.M2Core
-/
/- Source module: lemmas.WholeSeedCage -/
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

/-- No occupied original seed resident exists at or to the east of
    the physical line x=2m. Applies to ANY future requested position,
    regardless of its y-coordinate or the source's future history. -/
theorem core_whole_seed_vacant_of_x_ge_two_m
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (p : Pos) (hx : 2 * scaleInt m ≤ p 0) :
    S.seed p = none := by
  cases hval : S.seed p with
  | none => rfl
  | some srcTile =>
      have hbound :=
        core_whole_original_seed_cage
          S N m R hcore p srcTile hval
      have : False := by omega
      exact this.elim

/-- The analogous seed-vacancy statement above y=2m, useful
    independently of the one-copy east shift. -/
theorem core_whole_seed_vacant_of_y_ge_two_m
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (p : Pos) (hy : 2 * scaleInt m ≤ p 1) :
    S.seed p = none := by
  cases hval : S.seed p with
  | none => rfl
  | some srcTile =>
      have hbound :=
        core_whole_original_seed_cage
          S N m R hcore p srcTile hval
      have : False := by omega
      exact this.elim

/-- Whole-seed-fresh tail from a purely PHYSICAL east placement bound.
    No user-supplied seed-image property is needed. -/
theorem core_whole_seed_fresh_tail_of_x_ge_two_m
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (tail : List (PTile Label))
    (hEast : ∀ w ∈ tail, 2 * scaleInt m ≤ w.1 0) :
    ∀ w ∈ tail, S.seed w.1 = none := by
  intro w hw
  exact core_whole_seed_vacant_of_x_ge_two_m
    S N m R hcore w.1 (hEast w hw)

/-- Application: derive the SEED-FRESHNESS input of the already
    remotely verified whole-unlike separator from the actual Core.
    No caller-supplied seed image or seed-freshness axiom;
    only a REAL positive simple typed source-fence escape word
    and its physical east-position receipt are requested.

    The universal SOURCE fence is already derived by UniversalEastFence from
    hcore.sound / hcore.clean for ALL source-producible states. -/
theorem core_whole_unlike_separator_of_east_tail
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hcore : Simulation.ProductionCore R
      (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (htemp : S.TemperatureOne)
    (gamma : S.State)
    (hgamma : S.FiniteProduces S.seedState gamma)
    (root : PTile Label) (tail : List (PTile Label))
    (hroot : gamma.1 root.1 = some root.2)
    (hchain : PositiveLabeledPath
      S.glue.interactionLaw root tail)
    (hnodup : ((root :: tail).map Prod.fst).Nodup)
    (hinventory : ∀ w ∈ tail, w.2 ∈ S.tileSet)
    (hescape :
      ∃ endpoint ∈ tail,
        ((N : ℤ) + 3) * scaleInt m - 1 < endpoint.1 0)
    (hEast : ∀ w ∈ tail, 2 * scaleInt m ≤ w.1 0) :
    root.1 ∉ WholeMismatchSeparator.wholeUnlikePositions S gamma tail ∧
      ¬ BFreeSeedReachable S gamma
        (WholeMismatchSeparator.wholeUnlikePositions S gamma tail) root.1 := by
  exact UniversalEastFence.core_whole_unlike_separates_escape_root_of_seed_fresh
    S N m R hcore htemp gamma hgamma root tail
    hroot hchain hnodup hinventory hescape
    (core_whole_seed_fresh_tail_of_x_ge_two_m
      S N m R hcore tail hEast)

end WholeSeedCage
end MW17

#print axioms MW17.WholeSeedCage.core_represented_source_seed_le_target_seed
#print axioms MW17.WholeSeedCage.core_source_seed_decodes_only_origin
#print axioms MW17.WholeSeedCage.core_whole_seed_block_cage
#print axioms MW17.WholeSeedCage.core_whole_original_seed_cage
#print axioms MW17.WholeSeedCage.core_whole_original_seed_support_cage
#print axioms MW17.WholeSeedCage.core_whole_seed_vacant_of_x_ge_two_m
#print axioms MW17.WholeSeedCage.core_whole_seed_vacant_of_y_ge_two_m
#print axioms MW17.WholeSeedCage.core_whole_seed_fresh_tail_of_x_ge_two_m
#print axioms MW17.WholeSeedCage.core_whole_unlike_separator_of_east_tail

end

/- Original source header (imports hoisted):
import Definitions.Def_MW17_defs
-/
/- Source module: Lemmas.Record -/
section
set_option autoImplicit false


/-!
# F16/F17 base: the record of a path in `PU` (ANSWER-d8 §15 L3, verbatim)

`MW17.Record S m P` is the interface between F13 (one record per path, produced from L1/L2/VIS)
and F16/F17 (Claim U, Lemmas T, N, S, Theorem C).  The fields are R0-R4 (`vis`, `encl`, `low`,
`same`, `turn`, `cut`), R6 (`full`) and R4w (`clear`, through `SeedClearOf`).
-/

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
import Lemmas.ShapeFacts
import lemmas.RepKey
import lemmas.Z3Zone
import lemmas.WholeSeedCage
import Mathlib.Combinatorics.Pigeonhole
import Lemmas.Record
-/
/- Source module: lemmas.RepLemma58 -/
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

/-- The glue with index `u` lies on one of the first `|S|(3m+1)+1` columns beyond `ℓ` on side `s`
(paper S17, L1). Abscissae are doubled. -/
def InWindow {Label : Type*} [DecidableEq Label] (S : Tile.ATAM.System 2 Label) (m : ℕ+) (P : List (PTile Label))
    (s : Side) (u : ℕ) : Prop :=
  match s with
  | .plus => ell2 S m < mid2 P u 0 ∧
      mid2 P u 0 ≤ ell2 S m + 2 * ((S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 1)
  | .minus => ell2 S m - 2 * ((S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 1) ≤ mid2 P u 0 ∧
      mid2 P u 0 < ell2 S m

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

/-- The frozen form of Lemma 5.8 (no window). -/
theorem lemma_5_8_proof.{w} {Label : Type w} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (P : List (PTile Label)) (hP : HSuccessful S m P)
    (s : Side) (hvis : VisibleOnEllIn S m P s) :
    ∃ i j, Lemma58Pair S m P s i j := by
  obtain ⟨i, j, h, -, -⟩ := lemma_5_8_window_proof S htemp N hN m hEP P hP s hvis
  exact ⟨i, j, h⟩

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

/- Original source header (imports hoisted):
import lemmas.M2Core
import lemmas.NLarge
-/
/- Source module: lemmas.M2 -/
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

theorem vec2_zero (a b : ℤ) : (![a, b] : Pos) 0 = a := rfl
theorem vec2_one (a b : ℤ) : (![a, b] : Pos) 1 = b := rfl

theorem scaleInt_two : scaleInt (2 : ℕ+) = 2 := rfl

theorem blk2 (c : Pos) (i : Fin 2) : blockIndex 2 c i = c i / 2 := rfl

/-! ## Lists and labelled routes -/

section Lists

variable {α : Type*}

/-- The last entry of `p :: L`. -/
def lastN : α → List α → α
  | p, [] => p
  | _, c :: rest => lastN c rest

theorem lastN_mem_or (x : α) (L : List α) : lastN x L = x ∨ lastN x L ∈ L := by
  induction L generalizing x with
  | nil => exact Or.inl rfl
  | cons c rest ih =>
      rcases ih c with h | h
      · right
        show lastN c rest ∈ c :: rest
        rw [h]
        exact List.mem_cons.mpr (Or.inl rfl)
      · right
        exact List.mem_cons.mpr (Or.inr h)

end Lists

section Routes

variable {Label : Type v} [DecidableEq Label] {law : Model.InteractionLaw (GluePort Label)}

omit [DecidableEq Label] in
theorem plp_take {parent : PTile Label} {l : List (PTile Label)}
    (h : PositiveLabeledPath law parent l) (t : ℕ) :
    PositiveLabeledPath law parent (l.take t) := by
  induction h generalizing t with
  | nil => rw [List.take_nil]; exact .nil _
  | cons hs _ ih =>
      cases t with
      | zero => exact .nil _
      | succ t => exact .cons hs (ih t)

omit [DecidableEq Label] in
theorem plp_drop {parent : PTile Label} {l : List (PTile Label)}
    (h : PositiveLabeledPath law parent l) :
    ∀ i, i < l.length → PositiveLabeledPath law (tl l i) (l.drop (i + 1)) := by
  induction h with
  | nil => intro i hi; simp at hi
  | cons hs hr ih =>
      intro i hi
      cases i with
      | zero => simpa [tl] using hr
      | succ i => simpa [tl] using ih i (by simpa using hi)

omit [DecidableEq Label] in
theorem plp_step {parent : PTile Label} {l : List (PTile Label)}
    (h : PositiveLabeledPath law parent l) :
    ∀ i, i + 1 < l.length → PositiveRouteStep law (tl l i) (tl l (i + 1)) := by
  induction h with
  | nil => intro i hi; simp at hi
  | cons hs hr ih =>
      intro i hi
      cases i with
      | zero =>
          cases hr with
          | nil => simp at hi
          | cons hs2 _ => simpa [tl] using hs2
      | succ i => simpa [tl] using ih i (by simpa using hi)

omit [DecidableEq Label] in
/-- Trim a route from a seed cell after its last seed cell. -/
theorem trim (σ : RawAssembly 2 (GluePort Label)) (L : List (PTile Label)) :
    ∀ parent : PTile Label, PositiveLabeledPath law parent L →
      (∀ n ∈ L, ∀ t, σ n.1 = some t → t = n.2) →
      (∃ parent' L', σ parent'.1 = some parent'.2 ∧ PositiveLabeledPath law parent' L' ∧
        L'.Sublist L ∧ (∀ n ∈ L', σ n.1 = none) ∧ lastN parent' L' = lastN parent L) ∨
      (∀ n ∈ L, σ n.1 = none) := by
  induction L with
  | nil =>
      intro parent _ _
      right
      intro n hn
      cases hn
  | cons c rest ih =>
      intro parent hch hcomp
      cases hch with
      | cons hs hr =>
          have hcomp' : ∀ n ∈ rest, ∀ t, σ n.1 = some t → t = n.2 :=
            fun n hn => hcomp n (List.mem_cons.mpr (Or.inr hn))
          rcases ih c hr hcomp' with ⟨p', L', h1, h2, h3, h4, h5⟩ | hno
          · left
            exact ⟨p', L', h1, h2, h3.trans (List.sublist_cons_self _ _), h4, h5⟩
          · cases hc : σ c.1 with
            | none =>
                right
                intro n hn
                rcases List.mem_cons.mp hn with rfl | hn
                · exact hc
                · exact hno n hn
            | some t =>
                left
                have := hcomp c (List.mem_cons.mpr (Or.inl rfl)) t hc
                subst this
                exact ⟨c, rest, hc, hr, List.sublist_cons_self _ _, hno, rfl⟩

/-- The tile of `α` at `c`, with a default for empty cells. -/
def tA (α : RawAssembly 2 (GluePort Label)) (c : Pos) : TileType 2 (GluePort Label) :=
  (α c).getD default

omit [DecidableEq Label] in
theorem tA_spec {α : RawAssembly 2 (GluePort Label)} {c : Pos} (h : α c ≠ none) :
    α c = some (tA α c) := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp h
  simp [tA, ht]

/-- A binding-graph walk is a positive labelled route. -/
theorem walk_chain (G : GluePhysics Label) (α : RawAssembly 2 (GluePort Label)) {u w : Pos}
    (wk : (bindingGraph G.interactionLaw α).Walk u w) :
    α u ≠ none →
      PositiveLabeledPath G.interactionLaw (u, tA α u)
          (wk.support.tail.map fun c => (c, tA α c)) ∧
        (∀ c ∈ wk.support, α c ≠ none) ∧
        lastN (u, tA α u) (wk.support.tail.map fun c => (c, tA α c)) = (w, tA α w) := by
  induction wk with
  | nil =>
      intro hu
      simp only [SimpleGraph.Walk.support_nil, List.tail_cons, List.map_nil]
      refine ⟨.nil _, ?_, rfl⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hu
      · cases hc
  | @cons a b c hadj p ih =>
      intro hu
      have hb : Bonded G.interactionLaw α a b := hadj
      obtain ⟨f, _, hf2, hfp⟩ := hb
      have hv : α b ≠ none := by
        obtain ⟨t, ht⟩ := exists_neighbor_tile_of_positiveBond hfp
        rw [← hf2, ht]
        simp
      obtain ⟨ih1, ih2, ih3⟩ := ih hv
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
      refine ⟨?_, ?_, ?_⟩
      · rw [← SimpleGraph.Walk.cons_tail_support p, List.map_cons]
        rw [← SimpleGraph.Walk.cons_tail_support p] at ih1
        exact .cons (PositiveRouteStep.of_bonded (tA_spec hu) (tA_spec hv) hadj) ih1
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hu
        · exact ih2 x hx
      · rw [← SimpleGraph.Walk.cons_tail_support p, List.map_cons]
        rw [← SimpleGraph.Walk.cons_tail_support p] at ih3
        exact ih3

/-- **Seed path.**  At temperature one every non-seed tile of a producible state is the end
of a simple positive route from a seed tile that avoids the seed. -/
theorem seed_path (S : System 2 Label) (htemp : S.TemperatureOne) {α : S.State}
    (hα : S.Producible α) {p : Pos} (hp : α.1 p ≠ none) (hps : S.seed p = none) :
    ∃ (root : PTile Label) (H : List (PTile Label)), S.seed root.1 = some root.2 ∧
      PositiveLabeledPath S.glue.interactionLaw root H ∧ (H.map Prod.fst).Nodup ∧
      (∀ n ∈ H, n.2 ∈ S.tileSet) ∧ (∀ n ∈ H, S.seed n.1 = none) ∧ ∃ n ∈ H, n.1 = p := by
  have hsub : Configuration.IsSubconfiguration S.seed α.1 :=
    System.Produces.isSubconfiguration S hα
  obtain ⟨r, hr, ⟨⟨wk, hwk⟩⟩⟩ := System.Produces.seedBondPath S htemp hα hp
  obtain ⟨t0, ht0⟩ := Option.ne_none_iff_exists'.mp hr
  have hαr : α.1 r = some t0 := hsub r t0 ht0
  have hαr' : α.1 r ≠ none := by rw [hαr]; simp
  obtain ⟨hch, hocc, hlast⟩ := walk_chain S.glue α.1 wk hαr'
  have htA : tA α.1 r = t0 := by simp [tA, hαr]
  have hmemL : ∀ n ∈ wk.support.tail.map (fun c => (c, tA α.1 c)),
      n.1 ∈ wk.support ∧ n.2 = tA α.1 n.1 := by
    intro n hn
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
    exact ⟨List.mem_of_mem_tail hc, rfl⟩
  have hcomp : ∀ n ∈ wk.support.tail.map (fun c => (c, tA α.1 c)),
      ∀ t, S.seed n.1 = some t → t = n.2 := by
    intro n hn t ht
    obtain ⟨h1, h2⟩ := hmemL n hn
    have := hsub _ t ht
    rw [tA_spec (hocc _ h1)] at this
    rw [h2]
    exact (Option.some.inj this).symm
  have hrootσ : S.seed (r, tA α.1 r).1 = some (r, tA α.1 r).2 := by
    rw [htA]
    exact ht0
  have hmapL : (wk.support.tail.map (fun c => (c, tA α.1 c))).map Prod.fst =
      wk.support.tail := by
    simp [List.map_map, Function.comp_def]
  have hndL : ((wk.support.tail.map (fun c => (c, tA α.1 c))).map Prod.fst).Nodup := by
    rw [hmapL]
    exact hwk.support_nodup.sublist (List.tail_sublist _)
  obtain ⟨root, H, h1, h2, h3, h4, h5⟩ : ∃ (root : PTile Label) (H : List (PTile Label)),
      S.seed root.1 = some root.2 ∧ PositiveLabeledPath S.glue.interactionLaw root H ∧
      H.Sublist (wk.support.tail.map (fun c => (c, tA α.1 c))) ∧
      (∀ n ∈ H, S.seed n.1 = none) ∧
      lastN root H = lastN (r, tA α.1 r) (wk.support.tail.map (fun c => (c, tA α.1 c))) := by
    rcases trim S.seed _ _ hch hcomp with h | h
    · exact h
    · exact ⟨_, _, hrootσ, hch, List.Sublist.refl _, h, rfl⟩
  refine ⟨root, H, h1, h2, hndL.sublist (h3.map _), ?_, h4, ?_⟩
  · intro n hn
    obtain ⟨hs, he⟩ := hmemL n (h3.subset hn)
    rw [he]
    exact α.2.1 _ _ (tA_spec (hocc _ hs))
  · rw [hlast] at h5
    rcases lastN_mem_or root H with h | h
    · exfalso
      rw [h] at h5
      rw [h5] at h1
      rw [hps] at h1
      cases h1
    · exact ⟨_, h, by rw [h5]⟩

/-! ## Prefixes of a route -/

omit [DecidableEq Label] in
theorem tl_eq {l : List (PTile Label)} {i : ℕ} (h : i < l.length) : tl l i = l[i] :=
  List.getD_eq_getElem _ _ h

omit [DecidableEq Label] in
theorem tl_mem {l : List (PTile Label)} {i : ℕ} (h : i < l.length) : tl l i ∈ l := by
  rw [tl_eq h]
  simp

omit [DecidableEq Label] in
theorem ps_inj {H : List (PTile Label)} (hnd : (H.map Prod.fst).Nodup) {i j : ℕ}
    (hi : i < H.length) (hj : j < H.length) (h : ps H i = ps H j) : i = j := by
  have hi' : i < (H.map Prod.fst).length := by simpa using hi
  have hj' : j < (H.map Prod.fst).length := by simpa using hj
  apply (List.Nodup.getElem_inj_iff hnd (hi := hi') (hj := hj')).mp
  simp only [List.getElem_map]
  rw [← tl_eq hi, ← tl_eq hj]
  exact h

omit [DecidableEq Label] in
theorem grow_take_succ (c : RawAssembly 2 (GluePort Label)) {H : List (PTile Label)} {t : ℕ}
    (ht : t < H.length) :
    grow c (H.take (t + 1)) = (grow c (H.take t)).place (ps H t) (ty H t) := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, grow_append,
    grow_singleton]
  simp only [ps, ty, tl_eq ht]

theorem grow_take_lt (c : RawAssembly 2 (GluePort Label)) {H : List (PTile Label)}
    (hnd : (H.map Prod.fst).Nodup) :
    ∀ t, t ≤ H.length → ∀ i, i < t → grow c (H.take t) (ps H i) = some (ty H i) := by
  intro t
  induction t with
  | zero => intro _ i hi; omega
  | succ t ih =>
      intro ht i hi
      rw [grow_take_succ c (by omega)]
      by_cases h : i = t
      · subst h
        exact Configuration.place_same _ _ _
      · rw [Configuration.place_of_ne _ _
          (fun he => h (ps_inj hnd (by omega) (by omega) he))]
        exact ih (by omega) i (by omega)

omit [DecidableEq Label] in
theorem grow_take_not (c : RawAssembly 2 (GluePort Label)) {H : List (PTile Label)} :
    ∀ t, t ≤ H.length → ∀ c', (∀ i, i < t → ps H i ≠ c') →
      grow c (H.take t) c' = c c' := by
  intro t
  induction t with
  | zero => intro _ c' _; rfl
  | succ t ih =>
      intro ht c' hc
      rw [grow_take_succ c (by omega),
        Configuration.place_of_ne _ _ (fun he => hc t (by omega) he.symm)]
      exact ih (by omega) c' (fun i hi => hc i (by omega))

end Routes

/-! ## The `2 × 2` non-retreat lemma -/

theorem adj_coords {Label : Type v} {law : Model.InteractionLaw (GluePort Label)}
    {a b : PTile Label} (h : PositiveRouteStep law a b) :
    (a.1 0 = b.1 0 + 1 ∧ a.1 1 = b.1 1) ∨ (a.1 0 = b.1 0 - 1 ∧ a.1 1 = b.1 1) ∨
      (a.1 0 = b.1 0 ∧ a.1 1 = b.1 1 + 1) ∨ (a.1 0 = b.1 0 ∧ a.1 1 = b.1 1 - 1) := by
  obtain ⟨e, he, -⟩ := h
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  simp only [Position.translate_apply] at h0 h1
  rcases dir_cases e with rfl | rfl | rfl | rfl <;>
    simp only [east_step_zero, east_step_one, west_step_zero, west_step_one,
      north_step_zero, north_step_one, south_step_zero, south_step_one] at h0 h1 <;>
    omega

/-- **The `2 × 2` lemma.**  A simple unit-step walk `(x i, y i)` that, up to the index `tk`,
stays in `x ≤ 2k + 1` with `y ∈ {0, 1}` whenever `x ≥ 2k`, enters the strip `x ≥ 2k` at index
`a` from `x < 2k`, and is in the strip at `tk`, never leaves the strip between `a` and `tk`. -/
theorem no_retreat (x y : ℕ → ℤ) (k : ℤ) (a tk : ℕ)
    (hadj : ∀ i, i < tk →
      (x i = x (i + 1) + 1 ∧ y i = y (i + 1)) ∨ (x i = x (i + 1) - 1 ∧ y i = y (i + 1)) ∨
        (x i = x (i + 1) ∧ y i = y (i + 1) + 1) ∨ (x i = x (i + 1) ∧ y i = y (i + 1) - 1))
    (hinj : ∀ i j, i ≤ tk → j ≤ tk → i ≠ j → x i ≠ x j ∨ y i ≠ y j)
    (hrange : ∀ i, i ≤ tk → x i ≤ 2 * k + 1 ∧ (2 * k ≤ x i → 0 ≤ y i ∧ y i ≤ 1))
    (ha1 : 1 ≤ a) (hatk : a ≤ tk) (hxa : 2 * k ≤ x a) (hxa' : x (a - 1) < 2 * k)
    (htk : 2 * k ≤ x tk) : ∀ i, a ≤ i → i ≤ tk → 2 * k ≤ x i := by
  classical
  by_contra hcon
  push Not at hcon
  have hrspec := Nat.find_spec hcon
  have hrmin : ∀ i < Nat.find hcon, ¬ (a ≤ i ∧ i ≤ tk ∧ x i < 2 * k) :=
    fun i hi => Nat.find_min hcon hi
  generalize Nat.find hcon = r at hrspec hrmin
  obtain ⟨hr1, hr2, hr3⟩ := hrspec
  have hra : a < r := by
    rcases Nat.lt_or_ge a r with h | h
    · exact h
    · have : r = a := by omega
      subst this
      omega
  have hr' : 2 * k ≤ x (r - 1) := by
    have := hrmin (r - 1) (by omega)
    push Not at this
    exact this (by omega) (by omega)
  have hadjr := hadj (r - 1) (by omega)
  rw [show r - 1 + 1 = r by omega] at hadjr
  have hrtk : r < tk := by
    rcases Nat.lt_or_ge r tk with h | h
    · exact h
    · have : r = tk := by omega
      subst this
      omega
  have hex2 : ∃ s, r < s ∧ s ≤ tk ∧ 2 * k ≤ x s := ⟨tk, hrtk, le_rfl, htk⟩
  have hsspec := Nat.find_spec hex2
  have hsmin : ∀ i < Nat.find hex2, ¬ (r < i ∧ i ≤ tk ∧ 2 * k ≤ x i) :=
    fun i hi => Nat.find_min hex2 hi
  generalize Nat.find hex2 = s at hsspec hsmin
  obtain ⟨hs1, hs2, hs3⟩ := hsspec
  have hs' : x (s - 1) < 2 * k := by
    by_cases h : s - 1 = r
    · rw [h]
      exact hr3
    · have := hsmin (s - 1) (by omega)
      push Not at this
      exact this (by omega) (by omega)
  have hadjs := hadj (s - 1) (by omega)
  rw [show s - 1 + 1 = s by omega] at hadjs
  have hadja := hadj (a - 1) (by omega)
  rw [show a - 1 + 1 = a by omega] at hadja
  have Fr : x (r - 1) = 2 * k ∧ x r = 2 * k - 1 ∧ y r = y (r - 1) := by omega
  have Fs : x s = 2 * k := by omega
  have Fa : x a = 2 * k ∧ x (a - 1) = 2 * k - 1 ∧ y (a - 1) = y a := by omega
  have Ya := (hrange a hatk).2 hxa
  have Yr := (hrange (r - 1) (by omega)).2 hr'
  have Ys := (hrange s hs2).2 hs3
  by_cases har : a = r - 1
  · have i1 := hinj r (a - 1) hr2 (by omega) (by omega)
    rw [← har] at Fr
    omega
  · have i2 := hinj a (r - 1) hatk (by omega) har
    have i3 := hinj a s hatk hs2 (by omega)
    have i4 := hinj (r - 1) s (by omega) hs2 (by omega)
    omega

/-! ## Entries from a seed path -/

section Entry

variable {Label : Type v} [DecidableEq Label] {S : System 2 Label} {N : ℕ}
  {R : Representation 2 2 2 (TileType 2 (GluePort Label))
    (TileType 2 (GluePort (FlippedL.Label.{u} N)))}
  (hcore : Simulation.ProductionCore R (SliceEmbedding.sameDimension 2) S
    (FlippedL.system.{u} N))

include hcore

/-- **Entry at every column `k ∈ [2, N + 1]`** along a seed route whose prefixes are producible
and whose full growth decodes every column `≤ N + 1`. -/
theorem entry_of_path {root : PTile Label} {H : List (PTile Label)}
    (hch : PositiveLabeledPath S.glue.interactionLaw root H)
    (hnd : (H.map Prod.fst).Nodup) (hinv : ∀ n ∈ H, n.2 ∈ S.tileSet)
    (A : ℕ → S.State)
    (hA : ∀ t, S.FiniteProduces S.seedState (A t) ∧ (A t).1 = grow S.seed (H.take t))
    (hfinal : ∀ k, k ≤ N + 1 →
      R.decode (extract 2 (A H.length).1 (FlippedL.lpos N k)) ≠ none)
    {k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N + 1) :
    ∃ P y, P ∈ S.tileSet ∧ 0 ≤ y ∧ y < scaleInt 2 ∧ IsEntry S N 2 R k P y := by
  classical
  have hprod : ∀ t, S.Producible (A t) := fun t => Or.inl (hA t).1
  have hseed_blk : ∀ c, S.seed c ≠ none → blockIndex 2 c 0 ≤ 1 := fun c hc =>
    (halo hcore S.seed_producible le_rfl (by omega) (seed_image_none hcore le_rfl) hc).1
  have hlposk : FlippedL.lpos N k = ![(k : ℤ), 0] := FlippedL.lpos_of_le N hkN
  -- the activation index
  have hex : ∃ t, R.decode (extract 2 (A t).1 (FlippedL.lpos N k)) ≠ none :=
    ⟨_, hfinal k hkN⟩
  have hTspec := Nat.find_spec hex
  have hTmin : ∀ t < Nat.find hex, R.decode (extract 2 (A t).1 (FlippedL.lpos N k)) = none :=
    fun t ht => by simpa using Nat.find_min hex ht
  generalize Nat.find hex = T at hTspec hTmin
  have hA0 : (A 0).1 = S.seed := by rw [(hA 0).2]; rfl
  have hT0 : T ≠ 0 := by
    rintro rfl
    rw [hA0, seed_image_none hcore (by omega)] at hTspec
    exact hTspec rfl
  obtain ⟨tk, rfl⟩ : ∃ tk, T = tk + 1 := ⟨T - 1, by omega⟩
  have hnone_tk := hTmin tk (by omega)
  have hlen : tk < H.length := by
    by_contra hc
    have h1 : H.take (tk + 1) = H.take tk := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    apply hTspec
    rw [(hA _).2, h1, ← (hA tk).2]
    exact hnone_tk
  have hstep : (A (tk + 1)).1 = (A tk).1.place (ps H tk) (ty H tk) := by
    rw [(hA _).2, (hA _).2, grow_take_succ _ hlen]
  -- the activation tile lies in block `(k, 0)`
  have hact : blockIndex 2 (ps H tk) = FlippedL.lpos N k := by
    by_contra hc
    apply hTspec
    rw [hstep, extract_place_of_blockIndex_ne 2 _ _ _ _ hc]
    exact hnone_tk
  have hact0 : ps H tk 0 / 2 = k := by
    have := congrFun hact 0
    rw [blk2, hlposk, vec2_zero] at this
    exact this
  have hact1 : ps H tk 1 / 2 = 0 := by
    have := congrFun hact 1
    rw [blk2, hlposk, vec2_one] at this
    exact this
  -- confinement before activation
  have hrange : ∀ i, i ≤ tk →
      ps H i 0 ≤ 2 * k + 1 ∧ (2 * k ≤ ps H i 0 → 0 ≤ ps H i 1 ∧ ps H i 1 ≤ 1) := by
    intro i hi
    rcases Nat.lt_or_ge i tk with hlt | hge
    · have hocc : (A tk).1 (ps H i) ≠ none := by
        rw [(hA tk).2, grow_take_lt _ hnd tk (by omega) i hlt]
        simp
      obtain ⟨h1, h2⟩ := halo hcore (hprod tk) (by omega) hkN hnone_tk hocc
      rw [blk2] at h1
      rw [blk2, blk2, imp_iff_not_or] at h2
      omega
    · have : i = tk := by omega
      subst this
      omega
  -- the first entry index `a`
  have hexa : ∃ i, 2 * (k : ℤ) ≤ ps H i 0 := ⟨tk, by omega⟩
  have haspec := Nat.find_spec hexa
  have hamin : ∀ i < Nat.find hexa, ps H i 0 < 2 * k := fun i hi => by
    have := Nat.find_min hexa hi
    omega
  have hatk : Nat.find hexa ≤ tk := Nat.find_min' hexa (by omega : 2 * (k : ℤ) ≤ ps H tk 0)
  generalize Nat.find hexa = a at haspec hamin hatk
  -- the first tile of the route has `x ≤ 3`, so `a ≥ 1`
  have hx0 : ps H 0 0 ≤ 3 := by
    have hlen0 : 0 < H.length := by omega
    have hA1 : (A 1).1 = S.seed.place (ps H 0) (ty H 0) := by
      rw [(hA 1).2, grow_take_succ _ hlen0]
      rfl
    by_cases hb : blockIndex 2 (ps H 0) = FlippedL.lpos N 1
    · have := congrFun hb 0
      rw [blk2, FlippedL.lpos_of_le N (by omega), vec2_zero] at this
      omega
    · have hn1 : R.decode (extract 2 (A 1).1 (FlippedL.lpos N 1)) = none := by
        rw [hA1, extract_place_of_blockIndex_ne 2 _ _ _ _ hb]
        exact seed_image_none hcore le_rfl
      have hocc : (A 1).1 (ps H 0) ≠ none := by
        rw [hA1, Configuration.place_same]
        simp
      have := (halo hcore (hprod 1) le_rfl (by omega) hn1 hocc).1
      rw [blk2] at this
      omega
  have ha1 : 1 ≤ a := by
    by_contra h
    have : a = 0 := by omega
    subst this
    omega
  -- adjacency and simplicity
  have hadj : ∀ i, i < tk →
      (ps H i 0 = ps H (i + 1) 0 + 1 ∧ ps H i 1 = ps H (i + 1) 1) ∨
        (ps H i 0 = ps H (i + 1) 0 - 1 ∧ ps H i 1 = ps H (i + 1) 1) ∨
        (ps H i 0 = ps H (i + 1) 0 ∧ ps H i 1 = ps H (i + 1) 1 + 1) ∨
        (ps H i 0 = ps H (i + 1) 0 ∧ ps H i 1 = ps H (i + 1) 1 - 1) :=
    fun i hi => adj_coords (plp_step hch i (by omega))
  have hinj : ∀ i j, i ≤ tk → j ≤ tk → i ≠ j →
      ps H i 0 ≠ ps H j 0 ∨ ps H i 1 ≠ ps H j 1 := by
    intro i j hi hj hij
    by_cases h0 : ps H i 0 = ps H j 0
    · by_cases h1 : ps H i 1 = ps H j 1
      · exact absurd (ps_inj hnd (by omega) (by omega) (pos_ext h0 h1)) hij
      · exact Or.inr h1
    · exact Or.inl h0
  have hxa' : ps H (a - 1) 0 < 2 * k := hamin (a - 1) (by omega)
  have hnr := no_retreat (fun i => ps H i 0) (fun i => ps H i 1) k a tk hadj hinj hrange
    ha1 hatk haspec hxa' (by show 2 * (k : ℤ) ≤ ps H tk 0; omega)
  -- the parent tile `H_{a-1}` at `(2k - 1, y)`
  have hadja := hadj (a - 1) (by omega)
  rw [show a - 1 + 1 = a by omega] at hadja
  have hya := (hrange a hatk).2 haspec
  have hpos : (![scaleInt 2 * (k : ℤ) - 1, ps H a 1] : Pos) = ps H (a - 1) := by
    apply pos_ext
    · rw [vec2_zero, scaleInt_two]
      omega
    · rw [vec2_one]
      omega
  have hparent : (![scaleInt 2 * (k : ℤ) - 1, ps H a 1], ty H (a - 1)) = tl H (a - 1) := by
    rw [hpos]
    rfl
  have hsegsub : ((H.drop a).take (tk + 1 - a)).Sublist H :=
    (List.take_sublist _ _).trans (List.drop_sublist _ _)
  refine ⟨ty H (a - 1), ps H a 1, hinv _ (tl_mem (by omega)), hya.1,
    by rw [scaleInt_two]; omega, A a, (H.drop a).take (tk + 1 - a), (hA a).1,
    ?_, ?_, ?_, hnd.sublist (hsegsub.map _), fun n hn => hinv n (hsegsub.subset hn), ?_, ?_⟩
  · rw [hpos, (hA a).2]
    exact grow_take_lt _ hnd a (by omega) (a - 1) (by omega)
  · intro c hc
    have h0 := congrFun hc 0
    rw [blk2, hlposk, vec2_zero] at h0
    rw [(hA a).2, grow_take_not _ a (by omega) c (fun i hi he => by
      have := hamin i hi
      rw [he] at this
      omega)]
    by_contra hc'
    have := hseed_blk c hc'
    rw [blk2] at this
    omega
  · have hdrop := plp_drop hch (a - 1) (by omega)
    rw [show a - 1 + 1 = a by omega] at hdrop
    rw [hparent]
    exact plp_take hdrop _
  · intro n hn
    rw [List.mem_iff_getElem] at hn
    obtain ⟨j, hj, rfl⟩ := hn
    simp only [List.length_take, List.length_drop] at hj
    have hi : a + j < H.length := by omega
    have hget : ((H.drop a).take (tk + 1 - a))[j] = H[a + j] := by
      simp [List.getElem_take, List.getElem_drop]
    rw [hget, ← tl_eq hi]
    show blockIndex 2 (ps H (a + j)) = FlippedL.lpos N k
    have hx := hnr (a + j) (by omega) (by omega)
    have hr := hrange (a + j) (by omega)
    simp only at hx
    rw [imp_iff_not_or] at hr
    rw [hlposk]
    apply pos_ext
    · rw [blk2, vec2_zero]
      omega
    · rw [blk2, vec2_one]
      omega
  · have htake : H.take (tk + 1) = H.take a ++ (H.drop a).take (tk + 1 - a) := by
      conv_lhs => rw [show tk + 1 = a + (tk + 1 - a) by omega]
      rw [List.take_add]
    rw [(hA a).2, ← grow_append, ← htake, ← (hA (tk + 1)).2]
    exact hTspec

/-- Every column `k ∈ [2, N + 1]` has an entry. -/
theorem m2_entries (htemp : S.TemperatureOne) (hN1 : 1 ≤ N) :
    ∀ k, 2 ≤ k → k ≤ N + 1 →
      ∃ P y, P ∈ S.tileSet ∧ 0 ≤ y ∧ y < scaleInt 2 ∧ IsEntry S N 2 R k P y := by
  classical
  obtain ⟨τ, hτ, -, -, -, hcol⟩ := FlippedL.exists_prefix_state.{u} N
  obtain ⟨α, hα, himg⟩ := hcore.complete τ hτ
  have hdec : R.decode (extract 2 α.1 (FlippedL.columnPos N)) =
      some (FlippedL.columnTile.{u} N) := by
    have := congrFun himg (FlippedL.columnPos N)
    rw [Representation.represented_apply, SliceEmbedding.sameDimension_embed] at this
    rw [this]
    exact hcol
  have hEU : R.decode Configuration.empty = none := empty_undefined hcore
  have hocc : OccupiedBlock 2 α.1 (FlippedL.columnPos N) := by
    by_contra h
    rw [extract_eq_empty_of_not_occupiedBlock h, hEU] at hdec
    cases hdec
  obtain ⟨cell, hcell, hcellα⟩ := (occupiedBlock_iff_exists_physical α.1 _).mp hocc
  have hcb : blockIndex 2 cell = FlippedL.columnPos N := (mem_cells_iff 2 _ cell).mp hcell
  have hcb0 : cell 0 / 2 = (N : ℤ) + 1 := by
    have := congrFun hcb 0
    rw [blk2, FlippedL.columnPos, vec2_zero] at this
    exact this
  have hcs : S.seed cell = none := by
    by_contra h
    have := (halo hcore S.seed_producible le_rfl (by omega)
      (seed_image_none hcore le_rfl) h).1
    rw [blk2] at this
    omega
  obtain ⟨root, H, hroot, hch, hnd, hinv, hvac, n0, hn0, hn0p⟩ :=
    seed_path S htemp hα hcellα hcs
  have hpre : ∀ t, ∃ F : S.State, S.FiniteProduces S.seedState F ∧
      F.1 = grow S.seed (H.take t) := by
    intro t
    exact replay_grow S htemp S.seedState root (H.take t) hroot (plp_take hch t)
      (hnd.sublist ((List.take_sublist _ _).map _))
      (fun n hn => hinv n ((List.take_sublist _ _).subset hn))
      (fun n hn => hvac n ((List.take_sublist _ _).subset hn))
  choose A hA using hpre
  have hfin : ∀ k, k ≤ N + 1 →
      R.decode (extract 2 (A H.length).1 (FlippedL.lpos N k)) ≠ none := by
    have hAL : (A H.length).1 = grow S.seed H := by rw [(hA _).2, List.take_length]
    have hcellA : (A H.length).1 cell = some n0.2 := by
      rw [hAL, ← hn0p]
      exact grow_of_mem hnd hn0
    have hoccA : OccupiedBlock 2 (A H.length).1 (FlippedL.columnPos N) :=
      (occupiedBlock_iff_exists_physical _ _).mpr
        ⟨cell, hcell, by
          show (A H.length).1 cell ≠ none
          rw [hcellA]
          simp⟩
    obtain ⟨q, hq, hface⟩ := MapsCleanlyTo.nearRepresented_of_occupiedBlock
      (hcore.clean _ (Or.inl (hA _).1)) (FlippedL.columnPos_ne_origin N) hoccA
    rw [SliceEmbedding.sameDimension_embed] at hface
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hq
    have ht' : R.decode (extract 2 (A H.length).1 q) = some t := by simpa using ht
    obtain ⟨n, rfl⟩ := img_lpos hcore (Or.inl (hA _).1) ht'
    have hn : N + 1 ≤ n := by
      rcases FlippedL.lpos_coords N n with ⟨a, b, c⟩ | ⟨a, _, _⟩
      · rcases hface with heq | ⟨e, he⟩
        · have := congrFun heq 1
          rw [c, FlippedL.columnPos, vec2_one] at this
          omega
        · have h0 := congrFun he 0
          have h1 := congrFun he 1
          simp only [Position.translate_apply] at h0 h1
          rw [b, FlippedL.columnPos, vec2_zero] at h0
          rw [c, FlippedL.columnPos, vec2_one] at h1
          rcases dir_cases e with rfl | rfl | rfl | rfl <;>
            simp only [east_step_zero, east_step_one, west_step_zero, west_step_one,
              north_step_zero, north_step_one, south_step_zero, south_step_one] at h0 h1 <;>
            omega
      · omega
    intro k hk
    exact img_occ_le hcore (Or.inl (hA _).1) (by rw [ht']; simp) (by omega : k ≤ n)
  intro k hk2 hkN
  exact entry_of_path hcore hch hnd hinv A hA hfin hk2 hkN

end Entry

/-! ## THEOREM M2 and corollaries -/

/-- **THEOREM M2.**  For a temperature-one planar system `S` with `q = |S.tileSet|`, block
size `2` and `N ≥ 2q + 1`, no representation `R` gives the production core (soundness,
completeness, clean mapping) of `S` against `T_N`. -/
theorem m2 {Label : Type v} [DecidableEq Label] (S : System 2 Label)
    (htemp : S.TemperatureOne) (N : ℕ) (hN : 2 * S.tileSet.card + 1 ≤ N)
    (R : Representation 2 2 2 (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N)))) :
    ¬ Simulation.ProductionCore R (SliceEmbedding.sameDimension 2) S
      (FlippedL.system.{u} N) := by
  intro hcore
  have h := card_le_of_entries hcore htemp (m2_entries hcore htemp (by omega))
  have h2 : ((2 : ℕ+) : ℕ) = 2 := rfl
  rw [h2] at h
  omega

/-- M2 for the node's `EquivalentProductions`. -/
theorem m2_equivalentProductions {Label : Type v} [DecidableEq Label] (S : System 2 Label)
    (htemp : S.TemperatureOne) (N : ℕ) (hN : 2 * S.tileSet.card + 1 ≤ N)
    (R : Representation 2 2 2 (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N)))) :
    ¬ Simulation.EquivalentProductions R (SliceEmbedding.sameDimension 2) S
      (FlippedL.system.{u} N) :=
  fun h => m2 S htemp N hN R h.productionCore

/-- `MW17.section6_blocker` with its exact hypotheses at block size `m = 2`: since
`20 * (|S.tileSet| + 1) ≤ N` gives `2 |S.tileSet| + 1 ≤ N`, the hypotheses are inconsistent. -/
theorem section6_blocker_m_two {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N)
    (R : Tile.Blocks.Representation 2 2 2 (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N)) :
    ∃ α : S.State, S.Producible α ∧ (∀ p ∈ α.1.support, p 1 ≠ hHeight 2) ∧
      ∀ P : List (PTile Label), HSuccessful S 2 P → ConflictsWith P α.1 :=
  absurd hEP (m2_equivalentProductions S htemp N (by omega) R)

end MW17

#print axioms MW17.no_retreat
#print axioms MW17.seed_path
#print axioms MW17.entry_of_path
#print axioms MW17.m2_entries
#print axioms MW17.m2
#print axioms MW17.m2_equivalentProductions
#print axioms MW17.section6_blocker_m_two

end

/- Original source header (imports hoisted):
import lemmas.M2
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
-/
/- Source module: lemmas.ActivationRecord -/
section
set_option autoImplicit false


/-!
# Activation records and THEOREM A (`N ≤ C_m(q)`)

Source: A-GENERAL-M-GPT.md sec. 2-4 (claim), A-GENERAL-M-OPUS.md (cold audit, VALID; the
`a_2 = 0` write-up gap is absorbed here by recording crossings from the seed parent of the
route, so a first entry bonded to a seed tile is an ordinary crossing).

* `events X p L`: the crossings of the vertical line `x = X - 1/2` by the route `p :: L`, in
  order.  An eastward crossing `a → b` (`a.x < X ≤ b.x`) records `(y(b), type a)`, a westward
  crossing records `(y(a), type b)`: the height and the full tile type on the west side.
* `activationRecord m ρ k t`: the crossings of `x = mk - 1/2` by the seed route `ρ` up to its
  activation index `t` at column `k` (`IsActivation`).
* `record_props`: an activation record has odd length `≤ m`, pairwise distinct heights in
  `[0, m)` and tile types in `S.tileSet` (item 1).
* `splice`, `splice_spec`: the alternating splice, a lockstep recursion over the recipient
  route.  Recipient tiles west of the line are kept; at every recipient entry the next donor
  inside piece, translated by `v`, is inserted.  If the donor and recipient crossing lists agree,
  the result is a positive labelled route, simple, whose tiles are the recipient's western tiles
  and all translated donor inside tiles.
* `record_cross`: equal activation records at different columns `k, k' ∈ [2, N + 1]` (any two
  seed routes, possibly equal) contradict `ProductionCore` (item 2).
* `recordBound m q = ∑_{s odd, s ≤ m} m!/(m-s)! q^s`; `theorem_A`: `ProductionCore` forces
  `N ≤ recordBound m |S.tileSet|` (item 3), and `section6_blocker_of_lt_C`.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

/-! ## 1. Crossing lists, pieces and the alternating splice (pure list geometry) -/

section Lists

variable {Label : Type v}

/-- Translate a labelled tile. -/
def tr (v : Pos) (n : PTile Label) : PTile Label := (Position.translate v n.1, n.2)

/-- The ordered crossings of the line `x = X - 1/2` by the route `p :: L`. -/
def events (X : ℤ) : PTile Label → List (PTile Label) → List (ℤ × TileType 2 (GluePort Label))
  | _, [] => []
  | p, c :: rest =>
      (if p.1 0 < X ∧ X ≤ c.1 0 then [(c.1 1, p.2)]
        else if X ≤ p.1 0 ∧ c.1 0 < X then [(p.1 1, c.2)] else []) ++ events X c rest

theorem events_nil (X : ℤ) (p : PTile Label) : events X p [] = [] := rfl

theorem events_cons_E {X : ℤ} {p c : PTile Label} {rest : List (PTile Label)}
    (hp : p.1 0 < X) (hc : X ≤ c.1 0) :
    events X p (c :: rest) = (c.1 1, p.2) :: events X c rest := by
  show (if p.1 0 < X ∧ X ≤ c.1 0 then [(c.1 1, p.2)]
    else if X ≤ p.1 0 ∧ c.1 0 < X then [(p.1 1, c.2)] else []) ++ events X c rest = _
  rw [if_pos ⟨hp, hc⟩]
  rfl

theorem events_cons_W {X : ℤ} {p c : PTile Label} {rest : List (PTile Label)}
    (hp : X ≤ p.1 0) (hc : c.1 0 < X) :
    events X p (c :: rest) = (p.1 1, c.2) :: events X c rest := by
  show (if p.1 0 < X ∧ X ≤ c.1 0 then [(c.1 1, p.2)]
    else if X ≤ p.1 0 ∧ c.1 0 < X then [(p.1 1, c.2)] else []) ++ events X c rest = _
  rw [if_neg (by omega), if_pos ⟨hp, hc⟩]
  rfl

theorem events_cons_oo {X : ℤ} {p c : PTile Label} {rest : List (PTile Label)}
    (hp : p.1 0 < X) (hc : c.1 0 < X) : events X p (c :: rest) = events X c rest := by
  show (if p.1 0 < X ∧ X ≤ c.1 0 then [(c.1 1, p.2)]
    else if X ≤ p.1 0 ∧ c.1 0 < X then [(p.1 1, c.2)] else []) ++ events X c rest = _
  rw [if_neg (by omega), if_neg (by omega)]
  rfl

theorem events_cons_ii {X : ℤ} {p c : PTile Label} {rest : List (PTile Label)}
    (hp : X ≤ p.1 0) (hc : X ≤ c.1 0) : events X p (c :: rest) = events X c rest := by
  show (if p.1 0 < X ∧ X ≤ c.1 0 then [(c.1 1, p.2)]
    else if X ≤ p.1 0 ∧ c.1 0 < X then [(p.1 1, c.2)] else []) ++ events X c rest = _
  rw [if_neg (by omega), if_neg (by omega)]
  rfl

theorem events_out_nil {X : ℤ} :
    ∀ (D : List (PTile Label)) (p : PTile Label), p.1 0 < X → events X p D = [] →
      ∀ d ∈ D, d.1 0 < X
  | [], _, _, _ => fun _ h => by cases h
  | n :: r, p, hp, h => by
      by_cases hn : n.1 0 < X
      · rw [events_cons_oo hp hn] at h
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hn
        · exact events_out_nil r n hn h d hd
      · rw [events_cons_E hp (not_lt.mp hn)] at h
        cases h

/-- Drop the western tiles at the front of a route (keeping the last one as parent). -/
def skipOut (X : ℤ) : PTile Label → List (PTile Label) → PTile Label × List (PTile Label)
  | p, [] => (p, [])
  | p, n :: r => if n.1 0 < X then skipOut X n r else (p, n :: r)

/-- Split off the maximal run of eastern tiles at the front of a route; also return the last
tile of the run (or the parent if the run is empty). -/
def runIn (X : ℤ) :
    PTile Label → List (PTile Label) → List (PTile Label) × PTile Label × List (PTile Label)
  | p, [] => ([], p, [])
  | p, n :: r =>
      if X ≤ n.1 0 then (n :: (runIn X n r).1, (runIn X n r).2.1, (runIn X n r).2.2)
      else ([], p, n :: r)

variable (law : Model.InteractionLaw (GluePort Label))

theorem skipOut_spec (X : ℤ) : ∀ (D : List (PTile Label)) (p : PTile Label),
    (PositiveLabeledPath law p D →
      PositiveLabeledPath law (skipOut X p D).1 (skipOut X p D).2) ∧
    (p.1 0 < X → (skipOut X p D).1.1 0 < X) ∧
    (p.1 0 < X → events X p D = events X (skipOut X p D).1 (skipOut X p D).2) ∧
    (∀ d1 D1, (skipOut X p D).2 = d1 :: D1 → X ≤ d1.1 0) ∧
    (∀ d ∈ D, X ≤ d.1 0 → d ∈ (skipOut X p D).2) ∧
    (skipOut X p D).2.Sublist D
  | [], p => ⟨id, id, fun _ => rfl, fun _ _ h => (by cases h), fun _ h => (by cases h),
      List.Sublist.refl _⟩
  | n :: r, p => by
      by_cases hn : n.1 0 < X
      · have ih := skipOut_spec X r n
        have hs : skipOut X p (n :: r) = skipOut X n r := if_pos hn
        rw [hs]
        refine ⟨fun h => ?_, fun _ => ih.2.1 hn, fun hp => ?_, ih.2.2.2.1, fun d hd hdin => ?_,
          ih.2.2.2.2.2.trans (List.sublist_cons_self _ _)⟩
        · cases h with
          | cons _ hr => exact ih.1 hr
        · rw [events_cons_oo hp hn]
          exact ih.2.2.1 hn
        · rcases List.mem_cons.mp hd with rfl | hd
          · omega
          · exact ih.2.2.2.2.1 d hd hdin
      · have hs : skipOut X p (n :: r) = (p, n :: r) := if_neg hn
        rw [hs]
        refine ⟨id, id, fun _ => rfl, fun d1 D1 h => ?_, fun d hd _ => hd, List.Sublist.refl _⟩
        cases h
        omega

theorem runIn_spec (X : ℤ) : ∀ (D : List (PTile Label)) (p : PTile Label),
    (PositiveLabeledPath law p D →
      PositiveLabeledPath law p (runIn X p D).1 ∧
        PositiveLabeledPath law (runIn X p D).2.1 (runIn X p D).2.2) ∧
    lastN p (runIn X p D).1 = (runIn X p D).2.1 ∧
    (X ≤ p.1 0 → events X p D = events X (runIn X p D).2.1 (runIn X p D).2.2) ∧
    (X ≤ p.1 0 → X ≤ (runIn X p D).2.1.1 0) ∧
    (∀ n ∈ (runIn X p D).1, X ≤ n.1 0) ∧
    (runIn X p D).1 ++ (runIn X p D).2.2 = D ∧
    (∀ d1 D1, (runIn X p D).2.2 = d1 :: D1 → d1.1 0 < X)
  | [], p => ⟨fun _ => ⟨.nil _, .nil _⟩, rfl, fun _ => rfl, id, fun _ h => (by cases h), rfl,
      fun _ _ h => (by cases h)⟩
  | n :: r, p => by
      by_cases hn : X ≤ n.1 0
      · have ih := runIn_spec X r n
        have hs : runIn X p (n :: r) =
            (n :: (runIn X n r).1, (runIn X n r).2.1, (runIn X n r).2.2) := if_pos hn
        rw [hs]
        refine ⟨fun h => ?_, ih.2.1, fun hp => ?_, fun _ => ih.2.2.2.1 hn, fun x hx => ?_,
          by rw [List.cons_append, ih.2.2.2.2.2.1], ih.2.2.2.2.2.2⟩
        · cases h with
          | cons hs' hr => exact ⟨.cons hs' (ih.1 hr).1, (ih.1 hr).2⟩
        · rw [events_cons_ii hp hn]
          exact ih.2.2.1 hn
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hn
          · exact ih.2.2.2.2.1 x hx
      · have hs : runIn X p (n :: r) = ([], p, n :: r) := if_neg hn
        rw [hs]
        refine ⟨fun h => ⟨.nil _, h⟩, rfl, fun _ => rfl, id, fun _ h => (by cases h), rfl,
          fun d1 D1 h => ?_⟩
        cases h
        omega

omit law in
theorem plp_append {law : Model.InteractionLaw (GluePort Label)} {p : PTile Label}
    {A B : List (PTile Label)} (hA : PositiveLabeledPath law p A)
    (hB : PositiveLabeledPath law (lastN p A) B) : PositiveLabeledPath law p (A ++ B) := by
  induction hA with
  | nil => exact hB
  | cons hs _ ih => exact .cons hs (ih hB)

omit law in
theorem lastN_map_tr (v : Pos) : ∀ (A : List (PTile Label)) (p : PTile Label),
    lastN (tr v p) (A.map (tr v)) = tr v (lastN p A)
  | [], _ => rfl
  | c :: rest, _ => lastN_map_tr v rest c

omit law in
theorem cross_E {law : Model.InteractionLaw (GluePort Label)} {a b : PTile Label} {X : ℤ}
    (h : PositiveRouteStep law a b) (ha : a.1 0 < X) (hb : X ≤ b.1 0) :
    a.1 0 = X - 1 ∧ b.1 0 = X ∧ a.1 1 = b.1 1 := by
  rcases adj_coords h with h1 | h1 | h1 | h1 <;> omega

omit law in
theorem cross_W {law : Model.InteractionLaw (GluePort Label)} {a b : PTile Label} {X : ℤ}
    (h : PositiveRouteStep law a b) (ha : X ≤ a.1 0) (hb : b.1 0 < X) :
    a.1 0 = X ∧ b.1 0 = X - 1 ∧ a.1 1 = b.1 1 := by
  rcases adj_coords h with h1 | h1 | h1 | h1 <;> omega

omit law in
theorem tr_x (X X' : ℤ) (d : PTile Label) : (tr ![X' - X, 0] d).1 0 = X' - X + d.1 0 := by
  simp only [tr, Position.translate_apply, vec2_zero]

omit law in
theorem tr_y (X X' : ℤ) (d : PTile Label) : (tr ![X' - X, 0] d).1 1 = d.1 1 := by
  simp only [tr, Position.translate_apply, vec2_one, zero_add]

omit law in
theorem map_fst_tr (v : Pos) (l : List (PTile Label)) :
    (l.map (tr v)).map Prod.fst = (l.map Prod.fst).map (Position.translate v) := by
  simp [List.map_map, Function.comp_def, tr]

/-- **The alternating splice.**  Walk along the recipient route; keep its tiles west of `X'`;
at each recipient entry insert the next donor piece east of `X`, translated by `v`. -/
def splice (X X' : ℤ) (v : Pos) :
    PTile Label → List (PTile Label) → PTile Label → List (PTile Label) → List (PTile Label)
  | _, _, _, [] => []
  | dp, D, rp, c :: rest =>
      if c.1 0 < X' then
        if X' ≤ rp.1 0 then c :: splice X X' v (D.headD dp) D.tail c rest
        else c :: splice X X' v dp D c rest
      else if rp.1 0 < X' then
        (((skipOut X dp D).2.headD dp ::
            (runIn X ((skipOut X dp D).2.headD dp) (skipOut X dp D).2.tail).1).map (tr v)) ++
          splice X X' v (runIn X ((skipOut X dp D).2.headD dp) (skipOut X dp D).2.tail).2.1
            (runIn X ((skipOut X dp D).2.headD dp) (skipOut X dp D).2.tail).2.2 c rest
      else splice X X' v dp D c rest

omit law in
theorem splice_oo {X X' : ℤ} {v : Pos} {dp rp c : PTile Label} {D rest : List (PTile Label)}
    (hc : c.1 0 < X') (hr : ¬ X' ≤ rp.1 0) :
    splice X X' v dp D rp (c :: rest) = c :: splice X X' v dp D c rest := by
  simp only [splice, if_pos hc, if_neg hr]

omit law in
theorem splice_exit {X X' : ℤ} {v : Pos} {dp rp c : PTile Label} {D rest : List (PTile Label)}
    (hc : c.1 0 < X') (hr : X' ≤ rp.1 0) :
    splice X X' v dp D rp (c :: rest) = c :: splice X X' v (D.headD dp) D.tail c rest := by
  simp only [splice, if_pos hc, if_pos hr]

omit law in
theorem splice_entry {X X' : ℤ} {v : Pos} {dp rp c : PTile Label} {D rest : List (PTile Label)}
    (hc : ¬ c.1 0 < X') (hr : rp.1 0 < X') :
    splice X X' v dp D rp (c :: rest) =
      (((skipOut X dp D).2.headD dp ::
          (runIn X ((skipOut X dp D).2.headD dp) (skipOut X dp D).2.tail).1).map (tr v)) ++
        splice X X' v (runIn X ((skipOut X dp D).2.headD dp) (skipOut X dp D).2.tail).2.1
          (runIn X ((skipOut X dp D).2.headD dp) (skipOut X dp D).2.tail).2.2 c rest := by
  simp only [splice, if_neg hc, if_pos hr]

omit law in
theorem splice_ii {X X' : ℤ} {v : Pos} {dp rp c : PTile Label} {D rest : List (PTile Label)}
    (hc : ¬ c.1 0 < X') (hr : ¬ rp.1 0 < X') :
    splice X X' v dp D rp (c :: rest) = splice X X' v dp D c rest := by
  simp only [splice, if_neg hc, if_neg hr]

/-- **Splice specification.**  If donor and recipient have the same crossing list, the splice is
a positive labelled route from the current parent `ℓ`, simple, made of the recipient's western
tiles and all translated donor eastern tiles.  The invariant is either "both west, parent is the
recipient tile" or "both east, parent is the translated last donor tile, next donor tile west". -/
theorem splice_spec (X X' : ℤ) :
    ∀ (R : List (PTile Label)) (dp : PTile Label) (D : List (PTile Label)) (rp ℓ : PTile Label),
      PositiveLabeledPath law dp D → PositiveLabeledPath law rp R →
      (D.map Prod.fst).Nodup → (R.map Prod.fst).Nodup →
      events X dp D = events X' rp R →
      ((dp.1 0 < X ∧ rp.1 0 < X' ∧ ℓ = rp) ∨
        (X ≤ dp.1 0 ∧ X' ≤ rp.1 0 ∧ ℓ = tr ![X' - X, 0] dp ∧
          ∀ d D', D = d :: D' → d.1 0 < X)) →
      PositiveLabeledPath law ℓ (splice X X' ![X' - X, 0] dp D rp R) ∧
      ((splice X X' ![X' - X, 0] dp D rp R).map Prod.fst).Nodup ∧
      (∀ n ∈ splice X X' ![X' - X, 0] dp D rp R,
        (n ∈ R ∧ n.1 0 < X') ∨ ∃ d ∈ D, X ≤ d.1 0 ∧ n = tr ![X' - X, 0] d) ∧
      (∀ d ∈ D, X ≤ d.1 0 → tr ![X' - X, 0] d ∈ splice X X' ![X' - X, 0] dp D rp R) := by
  intro R
  induction R with
  | nil =>
      intro dp D rp ℓ _ _ _ _ hev hinv
      refine ⟨.nil _, List.nodup_nil, fun n hn => (by cases hn), fun d hd hdin => ?_⟩
      exfalso
      rw [events_nil] at hev
      rcases hinv with ⟨hdp, -, -⟩ | ⟨hdp, -, -, hhead⟩
      · exact absurd (events_out_nil D dp hdp hev d hd) (not_lt.mpr hdin)
      · cases D with
        | nil => cases hd
        | cons d0 D0 =>
            rw [events_cons_W hdp (hhead d0 D0 rfl)] at hev
            cases hev
  | cons c rest ih =>
      intro dp D rp ℓ hD hR hDn hRn hev hinv
      obtain ⟨hstep, hrest⟩ : PositiveRouteStep law rp c ∧ PositiveLabeledPath law c rest := by
        cases hR with
        | cons h1 h2 => exact ⟨h1, h2⟩
      rw [List.map_cons, List.nodup_cons] at hRn
      obtain ⟨hcR, hRn'⟩ := hRn
      by_cases hc : c.1 0 < X'
      · rcases hinv with ⟨hdp, hrp, rfl⟩ | ⟨hdp, hrp, rfl, hhead⟩
        · -- both west: keep `c`
          rw [splice_oo hc (not_le.mpr hrp)]
          rw [events_cons_oo hrp hc] at hev
          obtain ⟨i1, i2, i3, i4⟩ := ih dp D c c hD hrest hDn hRn' hev (Or.inl ⟨hdp, hc, rfl⟩)
          refine ⟨.cons hstep i1, ?_, ?_, fun d hd hdin => List.mem_cons_of_mem _ (i4 d hd hdin)⟩
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hmem => ?_, i2⟩
            obtain ⟨n, hn, hne⟩ := List.mem_map.mp hmem
            rcases i3 n hn with ⟨hnr, _⟩ | ⟨d, _, hdin, rfl⟩
            · exact hcR (List.mem_map.mpr ⟨n, hnr, hne⟩)
            · have := congrFun hne 0
              rw [tr_x] at this
              omega
          · intro n hn
            rcases List.mem_cons.mp hn with rfl | hn
            · exact Or.inl ⟨List.mem_cons.mpr (Or.inl rfl), hc⟩
            · rcases i3 n hn with ⟨h1, h2⟩ | h
              · exact Or.inl ⟨List.mem_cons_of_mem _ h1, h2⟩
              · exact Or.inr h
        · -- exit: the recipient leaves, the donor leaves at the same height
          rw [events_cons_W hrp hc] at hev
          cases D with
          | nil =>
              rw [events_nil] at hev
              cases hev
          | cons d D' =>
              have hd : d.1 0 < X := hhead d D' rfl
              rw [events_cons_W hdp hd] at hev
              simp only [List.cons.injEq, Prod.mk.injEq] at hev
              obtain ⟨⟨hy, hty⟩, hev'⟩ := hev
              rw [splice_exit hc hrp]
              simp only [List.headD_cons, List.tail_cons]
              obtain ⟨hstepD, hD'⟩ : PositiveRouteStep law dp d ∧ PositiveLabeledPath law d D' := by
                cases hD with
                | cons h1 h2 => exact ⟨h1, h2⟩
              rw [List.map_cons, List.nodup_cons] at hDn
              obtain ⟨i1, i2, i3, i4⟩ :=
                ih d D' c c hD' hrest hDn.2 hRn' hev' (Or.inl ⟨hd, hc, rfl⟩)
              have g1 := cross_W hstepD hdp hd
              have g2 := cross_W hstep hrp hc
              have htrd : tr ![X' - X, 0] d = c := by
                apply Prod.ext
                · apply pos_ext
                  · rw [tr_x]
                    omega
                  · rw [tr_y]
                    omega
                · exact hty
              have hseam : PositiveRouteStep law (tr ![X' - X, 0] dp) (tr ![X' - X, 0] d) :=
                hstepD.translate _
              rw [htrd] at hseam
              refine ⟨.cons hseam i1, ?_, ?_, ?_⟩
              · rw [List.map_cons, List.nodup_cons]
                refine ⟨fun hmem => ?_, i2⟩
                obtain ⟨n, hn, hne⟩ := List.mem_map.mp hmem
                rcases i3 n hn with ⟨hnr, _⟩ | ⟨d0, _, hdin, rfl⟩
                · exact hcR (List.mem_map.mpr ⟨n, hnr, hne⟩)
                · have := congrFun hne 0
                  rw [tr_x] at this
                  omega
              · intro n hn
                rcases List.mem_cons.mp hn with rfl | hn
                · exact Or.inl ⟨List.mem_cons.mpr (Or.inl rfl), hc⟩
                · rcases i3 n hn with ⟨h1, h2⟩ | ⟨d0, hd0, h3, h4⟩
                  · exact Or.inl ⟨List.mem_cons_of_mem _ h1, h2⟩
                  · exact Or.inr ⟨d0, List.mem_cons_of_mem _ hd0, h3, h4⟩
              · intro d0 hd0 hdin
                rcases List.mem_cons.mp hd0 with rfl | hd0
                · omega
                · exact List.mem_cons_of_mem _ (i4 d0 hd0 hdin)
      · have hc' : X' ≤ c.1 0 := not_lt.mp hc
        rcases hinv with ⟨hdp, hrp, hℓ⟩ | ⟨hdp, hrp, rfl, hhead⟩
        · -- entry: insert the next donor piece
          subst ℓ
          rw [events_cons_E hrp hc'] at hev
          obtain ⟨S1, S2, S3, S4, S5, S6⟩ := skipOut_spec law X D dp
          rw [S3 hdp] at hev
          have hdq : (skipOut X dp D).1.1 0 < X := S2 hdp
          rw [splice_entry hc hrp]
          rcases hs : (skipOut X dp D).2 with _ | ⟨d1, D1⟩
          · rw [hs, events_nil] at hev
            cases hev
          · rw [hs] at hev S1 S6
            simp only [List.headD_cons, List.tail_cons]
            have hd1 : X ≤ d1.1 0 := S4 d1 D1 hs
            rw [events_cons_E hdq hd1] at hev
            simp only [List.cons.injEq, Prod.mk.injEq] at hev
            obtain ⟨⟨hy, hty⟩, hev'⟩ := hev
            obtain ⟨hstepq, hD1⟩ : PositiveRouteStep law (skipOut X dp D).1 d1 ∧
                PositiveLabeledPath law d1 D1 := by
              cases S1 hD with
              | cons h1 h2 => exact ⟨h1, h2⟩
            obtain ⟨R1, R2, R3, R4, R5, R6, R7⟩ := runIn_spec law X D1 d1
            obtain ⟨hrun, hrest'⟩ := R1 hD1
            have hev'' := (R3 hd1).symm.trans hev'
            -- positions of `d1 :: run ++ rest'` are distinct
            have hnd1 : ((d1 :: D1).map Prod.fst).Nodup := hDn.sublist (S6.map _)
            rw [← R6] at hnd1
            have hnd2 : ((d1 :: (runIn X d1 D1).1).map Prod.fst ++
                (runIn X d1 D1).2.2.map Prod.fst).Nodup := by
              rw [← List.map_append]
              exact hnd1
            rw [List.nodup_append] at hnd2
            obtain ⟨hndA, hndB, hdisj⟩ := hnd2
            obtain ⟨i1, i2, i3, i4⟩ := ih _ _ c _ hrest' hrest hndB hRn' hev''
              (Or.inr ⟨R4 hd1, hc', rfl, R7⟩)
            have hsub1 : ∀ x ∈ d1 :: (runIn X d1 D1).1, x ∈ D := by
              intro x hx
              apply S6.subset
              rcases List.mem_cons.mp hx with rfl | hx
              · exact List.mem_cons.mpr (Or.inl rfl)
              · rw [← R6]
                exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
            have hsub2 : ∀ x ∈ (runIn X d1 D1).2.2, x ∈ D := by
              intro x hx
              apply S6.subset
              rw [← R6]
              exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)
            have hinA : ∀ x ∈ d1 :: (runIn X d1 D1).1, X ≤ x.1 0 := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact hd1
              · exact R5 x hx
            have g1 := cross_E hstepq hdq hd1
            have g2 := cross_E hstep hrp hc'
            have htrq : tr ![X' - X, 0] (skipOut X dp D).1 = rp := by
              apply Prod.ext
              · apply pos_ext
                · rw [tr_x]
                  omega
                · rw [tr_y]
                  omega
              · exact hty
            have hseam : PositiveRouteStep law (tr ![X' - X, 0] (skipOut X dp D).1)
                (tr ![X' - X, 0] d1) := hstepq.translate _
            rw [htrq] at hseam
            have hA : PositiveLabeledPath law rp
                ((d1 :: (runIn X d1 D1).1).map (tr ![X' - X, 0])) :=
              .cons hseam (hrun.translate _)
            have hlast : lastN rp ((d1 :: (runIn X d1 D1).1).map (tr ![X' - X, 0])) =
                tr ![X' - X, 0] (runIn X d1 D1).2.1 := by
              rw [List.map_cons]
              show lastN (tr ![X' - X, 0] d1) ((runIn X d1 D1).1.map (tr ![X' - X, 0])) = _
              rw [lastN_map_tr, R2]
            refine ⟨plp_append hA (by rw [hlast]; exact i1), ?_, ?_, ?_⟩
            · rw [List.map_append, List.nodup_append]
              refine ⟨?_, i2, ?_⟩
              · rw [map_fst_tr]
                exact hndA.map (Position.translate_injective _)
              · intro a ha b hb hab
                rw [map_fst_tr] at ha
                obtain ⟨xa, hxa, rfl⟩ := List.mem_map.mp ha
                obtain ⟨xA, hxA, rfl⟩ := List.mem_map.mp hxa
                obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hb
                rcases i3 n hn with ⟨_, hnx⟩ | ⟨y, hy0, _, rfl⟩
                · have := congrFun hab 0
                  have hx := hinA xA hxA
                  simp only [Position.translate_apply, vec2_zero] at this
                  omega
                · have hab' : xA.1 = y.1 := Position.translate_injective _ hab
                  exact hdisj _ (List.mem_map.mpr ⟨xA, hxA, rfl⟩) _
                    (List.mem_map.mpr ⟨y, hy0, rfl⟩) hab'
            · intro n hn
              rcases List.mem_append.mp hn with hn | hn
              · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
                exact Or.inr ⟨x, hsub1 x hx, hinA x hx, rfl⟩
              · rcases i3 n hn with ⟨h1, h2⟩ | ⟨y, hy0, h3, h4⟩
                · exact Or.inl ⟨List.mem_cons_of_mem _ h1, h2⟩
                · exact Or.inr ⟨y, hsub2 y hy0, h3, h4⟩
            · intro d hd hdin
              have hd' := S5 d hd hdin
              rw [hs] at hd'
              rcases List.mem_cons.mp hd' with rfl | hd'
              · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_cons.mpr (Or.inl rfl), rfl⟩)
              · rw [← R6] at hd'
                rcases List.mem_append.mp hd' with hd' | hd'
                · exact List.mem_append_left _
                    (List.mem_map.mpr ⟨d, List.mem_cons_of_mem _ hd', rfl⟩)
                · exact List.mem_append_right _ (i4 d hd' hdin)
        · -- both east: skip the recipient tile
          rw [splice_ii hc (not_lt.mpr hrp)]
          rw [events_cons_ii hrp hc'] at hev
          obtain ⟨i1, i2, i3, i4⟩ :=
            ih dp D c _ hD hrest hDn hRn' hev (Or.inr ⟨hdp, hc', rfl, hhead⟩)
          refine ⟨i1, i2, fun n hn => ?_, i4⟩
          rcases i3 n hn with ⟨h1, h2⟩ | h
          · exact Or.inl ⟨List.mem_cons_of_mem _ h1, h2⟩
          · exact Or.inr h

/-! ### Properties of crossing lists -/

omit law in
theorem events_types : ∀ (L : List (PTile Label)) (p : PTile Label) (X : ℤ),
    ∀ e ∈ events X p L, ∃ n ∈ p :: L, e.2 = n.2
  | [], _, _ => fun _ h => by cases h
  | c :: rest, p, X => by
      intro e he
      rw [show events X p (c :: rest) = _ from rfl] at he
      rcases List.mem_append.mp he with he | he
      · split_ifs at he
        · rw [List.mem_singleton] at he
          exact ⟨p, List.mem_cons.mpr (Or.inl rfl), by rw [he]⟩
        · rw [List.mem_singleton] at he
          exact ⟨c, List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)), by rw [he]⟩
        · cases he
      · obtain ⟨n, hn, h⟩ := events_types rest c X e he
        exact ⟨n, List.mem_cons_of_mem _ hn, h⟩

omit law in
theorem events_heights : ∀ (L : List (PTile Label)) (p : PTile Label) (X : ℤ),
    ∀ e ∈ events X p L, ∃ n ∈ p :: L, X ≤ n.1 0 ∧ n.1 1 = e.1
  | [], _, _ => fun _ h => by cases h
  | c :: rest, p, X => by
      intro e he
      rw [show events X p (c :: rest) = _ from rfl] at he
      rcases List.mem_append.mp he with he | he
      · split_ifs at he with h1 h2
        · rw [List.mem_singleton] at he
          exact ⟨c, List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)), h1.2, by rw [he]⟩
        · rw [List.mem_singleton] at he
          exact ⟨p, List.mem_cons.mpr (Or.inl rfl), h2.1, by rw [he]⟩
        · cases he
      · obtain ⟨n, hn, h⟩ := events_heights rest c X e he
        exact ⟨n, List.mem_cons_of_mem _ hn, h⟩

/-- Both cells of the crossed edge belong to the route. -/
theorem events_edge (X : ℤ) : ∀ (L : List (PTile Label)) (p : PTile Label),
    PositiveLabeledPath law p L →
    ∀ e ∈ events X p L, ∃ u ∈ p :: L, ∃ w ∈ p :: L,
      u.1 0 = X - 1 ∧ u.1 1 = e.1 ∧ w.1 0 = X ∧ w.1 1 = e.1
  | [], _, _ => fun _ h => by cases h
  | c :: rest, p, hch => by
      obtain ⟨hstep, hrest⟩ : PositiveRouteStep law p c ∧ PositiveLabeledPath law c rest := by
        cases hch with
        | cons h1 h2 => exact ⟨h1, h2⟩
      intro e he
      rw [show events X p (c :: rest) = _ from rfl] at he
      rcases List.mem_append.mp he with he | he
      · split_ifs at he with h1 h2
        · rw [List.mem_singleton] at he
          subst he
          have g := cross_E hstep h1.1 h1.2
          exact ⟨p, List.mem_cons.mpr (Or.inl rfl), c,
            List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)), g.1, g.2.2, g.2.1, rfl⟩
        · rw [List.mem_singleton] at he
          subst he
          have g := cross_W hstep h2.1 h2.2
          exact ⟨c, List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)), p,
            List.mem_cons.mpr (Or.inl rfl), g.2.1, g.2.2.symm, g.1, rfl⟩
        · cases he
      · obtain ⟨u, hu, w, hw, h⟩ := events_edge X rest c hrest e he
        exact ⟨u, List.mem_cons_of_mem _ hu, w, List.mem_cons_of_mem _ hw, h⟩

/-- The heights of a simple route's crossings are pairwise distinct: two crossings at one
height use the same lattice edge. -/
theorem events_nodup (X : ℤ) : ∀ (L : List (PTile Label)) (p : PTile Label),
    PositiveLabeledPath law p L → ((p :: L).map Prod.fst).Nodup →
    ((events X p L).map Prod.fst).Nodup
  | [], _, _, _ => List.nodup_nil
  | c :: rest, p, hch, hnd => by
      obtain ⟨hstep, hrest⟩ : PositiveRouteStep law p c ∧ PositiveLabeledPath law c rest := by
        cases hch with
        | cons h1 h2 => exact ⟨h1, h2⟩
      have hnd' := hnd
      rw [List.map_cons, List.nodup_cons] at hnd'
      have ih := events_nodup X rest c hrest hnd'.2
      have hp : p.1 ∉ (c :: rest).map Prod.fst := hnd'.1
      have key : ∀ y : ℤ, (p.1 0 = X - 1 ∨ p.1 0 = X) → p.1 1 = y →
          y ∉ (events X c rest).map Prod.fst := by
        intro y hpx hpy hy
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
        obtain ⟨u, hu, w, hw, hu0, hu1, hw0, hw1⟩ := events_edge law X rest c hrest e he
        rcases hpx with hpx | hpx
        · exact hp (List.mem_map.mpr ⟨u, hu, pos_ext (by rw [hu0, hpx]) (by rw [hu1, hpy])⟩)
        · exact hp (List.mem_map.mpr ⟨w, hw, pos_ext (by rw [hw0, hpx]) (by rw [hw1, hpy])⟩)
      by_cases h1 : p.1 0 < X ∧ X ≤ c.1 0
      · rw [events_cons_E h1.1 h1.2, List.map_cons, List.nodup_cons]
        have g := cross_E hstep h1.1 h1.2
        exact ⟨key _ (Or.inl g.1) g.2.2, ih⟩
      · by_cases h2 : X ≤ p.1 0 ∧ c.1 0 < X
        · rw [events_cons_W h2.1 h2.2, List.map_cons, List.nodup_cons]
          have g := cross_W hstep h2.1 h2.2
          exact ⟨key _ (Or.inr g.1) rfl, ih⟩
        · have he : events X p (c :: rest) = events X c rest := by
            show (if p.1 0 < X ∧ X ≤ c.1 0 then [(c.1 1, p.2)]
              else if X ≤ p.1 0 ∧ c.1 0 < X then [(p.1 1, c.2)] else []) ++
                events X c rest = _
            rw [if_neg h1, if_neg h2]
            rfl
          rw [he]
          exact ih

omit law in
/-- Parity: a route from a western parent to an eastern last tile crosses an odd number of
times. -/
theorem events_parity (X : ℤ) : ∀ (L : List (PTile Label)) (p : PTile Label),
    ((events X p L).length + (if X ≤ p.1 0 then 1 else 0)) % 2 =
      (if X ≤ (lastN p L).1 0 then 1 else 0)
  | [], p => by
      show (0 + (if X ≤ p.1 0 then 1 else 0)) % 2 = (if X ≤ p.1 0 then 1 else 0)
      split_ifs <;> rfl
  | c :: rest, p => by
      have ih := events_parity X rest c
      have hl : lastN p (c :: rest) = lastN c rest := rfl
      rw [hl]
      generalize (if X ≤ (lastN c rest).1 0 then 1 else 0) = r at ih ⊢
      by_cases hp : X ≤ p.1 0 <;> by_cases hc : X ≤ c.1 0
      · rw [events_cons_ii hp hc, if_pos hp]
        rw [if_pos hc] at ih
        exact ih
      · rw [events_cons_W hp (not_le.mp hc), if_pos hp, List.length_cons]
        rw [if_neg hc] at ih
        omega
      · rw [events_cons_E (not_le.mp hp) hc, if_neg hp, List.length_cons]
        rw [if_pos hc] at ih
        omega
      · rw [events_cons_oo (not_le.mp hp) (not_le.mp hc), if_neg hp]
        rw [if_neg hc] at ih
        exact ih

end Lists

/-! ## 2. Block coordinates at a general block size -/

section Coords

variable {m : ℕ+} {c : Pos} {i : Fin 2} {k : ℤ}

theorem lt_of_blk_le (h : blockIndex m c i ≤ k) : c i < scaleInt m * k + scaleInt m := by
  obtain ⟨-, h2⟩ := coordinate_bounds_of_blockIndex_eq m c i _ rfl
  have h3 : scaleInt m * (blockIndex m c i + 1) ≤ scaleInt m * (k + 1) :=
    mul_le_mul_of_nonneg_left (by omega) (scaleInt_pos m).le
  have e : scaleInt m * (k + 1) = scaleInt m * k + scaleInt m := by ring
  linarith

theorem le_of_blk_ge (h : k ≤ blockIndex m c i) : scaleInt m * k ≤ c i := by
  obtain ⟨h1, -⟩ := coordinate_bounds_of_blockIndex_eq m c i _ rfl
  have h3 : scaleInt m * k ≤ scaleInt m * blockIndex m c i :=
    mul_le_mul_of_nonneg_left h (scaleInt_pos m).le
  linarith

theorem blk_ge_of_le (h : scaleInt m * k ≤ c i) : k ≤ blockIndex m c i := by
  by_contra hc
  have h1 := lt_of_blk_le (m := m) (c := c) (i := i) (k := k - 1) (by omega)
  have e : scaleInt m * (k - 1) + scaleInt m = scaleInt m * k := by ring
  linarith

theorem blk_le_of_lt (h : c i < scaleInt m * k + scaleInt m) : blockIndex m c i ≤ k := by
  by_contra hc
  have h1 := le_of_blk_ge (m := m) (c := c) (i := i) (k := k + 1) (by omega)
  have e : scaleInt m * (k + 1) = scaleInt m * k + scaleInt m := by ring
  linarith

theorem two_mul_le (hk : 2 ≤ k) : 2 * scaleInt m ≤ scaleInt m * k := by
  have := mul_le_mul_of_nonneg_left hk (scaleInt_pos m).le
  linarith

end Coords

/-! ## 3. Seed routes, activation, and the activation record -/

/-- A seed route: a simple positive labelled route of tiles of `S`, starting at a seed tile
and avoiding the seed. -/
structure SeedRoute {Label : Type v} [DecidableEq Label] (S : System 2 Label) where
  root : PTile Label
  path : List (PTile Label)
  root_seed : S.seed root.1 = some root.2
  chain : PositiveLabeledPath S.glue.interactionLaw root path
  nodup : (path.map Prod.fst).Nodup
  inventory : ∀ n ∈ path, n.2 ∈ S.tileSet
  off_seed : ∀ n ∈ path, S.seed n.1 = none

section Record

variable {Label : Type v} [DecidableEq Label] {S : System 2 Label} {N : ℕ} {m : ℕ+}

/-- `t` is an activation index of column `k` along `ρ`: block `(k, 0)` is undecoded on the
prefix `σ ∪ ρ_{<t}` and decoded on `σ ∪ ρ_{≤t}`. -/
def IsActivation (R : Representation 2 2 m (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (ρ : SeedRoute S) (k t : ℕ) : Prop :=
  t < ρ.path.length ∧
    R.decode (extract m (grow S.seed (ρ.path.take t)) (FlippedL.lpos N k)) = none ∧
    R.decode (extract m (grow S.seed (ρ.path.take (t + 1))) (FlippedL.lpos N k)) ≠ none

/-- **The activation record** of column `k` along `ρ` with activation index `t`: the ordered
crossings of the west boundary `x = mk - 1/2` of block column `k` by the route from the seed
tile `ρ.root` up to and including the activation tile, each with its height and the full tile
type on the west side. -/
def activationRecord (m : ℕ+) (ρ : SeedRoute S) (k t : ℕ) :
    List (ℤ × TileType 2 (GluePort Label)) :=
  events (scaleInt m * k) ρ.root (ρ.path.take (t + 1))

omit [DecidableEq Label] in
theorem lastN_concat {α : Type*} : ∀ (p : α) (l : List α) (a : α), lastN p (l ++ [a]) = a
  | _, [], _ => rfl
  | _, c :: rest, a => lastN_concat c rest a

theorem SeedRoute.prefix (htemp : S.TemperatureOne) (ρ : SeedRoute S) (t : ℕ) :
    ∃ F : S.State, S.FiniteProduces S.seedState F ∧ F.1 = grow S.seed (ρ.path.take t) :=
  replay_grow S htemp S.seedState ρ.root (ρ.path.take t) ρ.root_seed (plp_take ρ.chain t)
    (ρ.nodup.sublist ((List.take_sublist _ _).map _))
    (fun n hn => ρ.inventory n ((List.take_sublist _ _).subset hn))
    (fun n hn => ρ.off_seed n ((List.take_sublist _ _).subset hn))

theorem SeedRoute.nodup_root (ρ : SeedRoute S) (t : ℕ) :
    ((ρ.root :: ρ.path.take t).map Prod.fst).Nodup := by
  rw [List.map_cons, List.nodup_cons]
  refine ⟨fun h => ?_, ρ.nodup.sublist ((List.take_sublist _ _).map _)⟩
  obtain ⟨n, hn, he⟩ := List.mem_map.mp h
  have := ρ.off_seed n ((List.take_sublist _ _).subset hn)
  rw [he, ρ.root_seed] at this
  cases this

variable {R : Representation 2 2 m (TileType 2 (GluePort Label))
    (TileType 2 (GluePort (FlippedL.Label.{u} N)))}
  (hcore : Simulation.ProductionCore R (SliceEmbedding.sameDimension 2) S
    (FlippedL.system.{u} N))

include hcore

/-- Seed tiles lie west of `x = 2m`. -/
theorem seed_west {c : Pos} (hc : S.seed c ≠ none) : c 0 < 2 * scaleInt m := by
  have h1 := (halo hcore S.seed_producible le_rfl (by omega)
    (seed_image_none hcore le_rfl) hc).1
  have h2 := lt_of_blk_le (k := 1) h1
  linarith

/-- **Confinement up to activation** (halo before activation, activation-location fact). -/
theorem activation_confine (htemp : S.TemperatureOne) {ρ : SeedRoute S} {k t : ℕ}
    (hk2 : 2 ≤ k) (hkN : k ≤ N + 1) (hact : IsActivation R ρ k t) :
    (∀ n ∈ ρ.root :: ρ.path.take (t + 1), n.1 0 < scaleInt m * k + scaleInt m ∧
      (scaleInt m * k ≤ n.1 0 → 0 ≤ n.1 1 ∧ n.1 1 < scaleInt m)) ∧
    ρ.root.1 0 < scaleInt m * k ∧
    scaleInt m * k ≤ (lastN ρ.root (ρ.path.take (t + 1))).1 0 := by
  obtain ⟨hlen, hnone, hdec⟩ := hact
  obtain ⟨A, hA, hAv⟩ := ρ.prefix htemp t
  have hAp : S.Producible A := Or.inl hA
  have hnoneA : R.decode (extract m A.1 (FlippedL.lpos N k)) = none := by rw [hAv]; exact hnone
  have hlposk : FlippedL.lpos N k = ![(k : ℤ), 0] := FlippedL.lpos_of_le N hkN
  have hk2' : (2 : ℤ) ≤ k := by exact_mod_cast hk2
  have h2m := two_mul_le (m := m) hk2'
  have hroot : ρ.root.1 0 < scaleInt m * k := by
    have := seed_west hcore (c := ρ.root.1) (by rw [ρ.root_seed]; simp)
    linarith
  have htake : ρ.path.take (t + 1) = ρ.path.take t ++ [tl ρ.path t] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some, tl_eq hlen]
  -- the activation tile lies in block `(k, 0)`
  have hact : blockIndex m (ps ρ.path t) = FlippedL.lpos N k := by
    by_contra hc
    apply hdec
    rw [grow_take_succ _ hlen, extract_place_of_blockIndex_ne m _ _ _ _ hc]
    exact hnone
  have ha0 : blockIndex m (ps ρ.path t) 0 = k := by
    have := congrFun hact 0
    rwa [hlposk, vec2_zero] at this
  have ha1 : blockIndex m (ps ρ.path t) 1 = 0 := by
    have := congrFun hact 1
    rwa [hlposk, vec2_one] at this
  have hbox : ∀ c : Pos, blockIndex m c 0 ≤ k → (blockIndex m c 0 = k → blockIndex m c 1 = 0) →
      c 0 < scaleInt m * k + scaleInt m ∧
        (scaleInt m * k ≤ c 0 → 0 ≤ c 1 ∧ c 1 < scaleInt m) := by
    intro c h1 h2
    refine ⟨lt_of_blk_le h1, fun hx => ?_⟩
    have h3 := blk_ge_of_le hx
    have h4 := h2 (by omega)
    have h5 := le_of_blk_ge (k := 0) (le_of_eq h4.symm)
    have h6 := lt_of_blk_le (k := 0) (le_of_eq h4)
    simp only [mul_zero, zero_add] at h5 h6
    exact ⟨h5, h6⟩
  refine ⟨fun n hn => ?_, hroot, ?_⟩
  · rcases List.mem_cons.mp hn with rfl | hn
    · exact ⟨by linarith [scaleInt_pos m], fun hx => absurd hx (not_le.mpr hroot)⟩
    · rw [htake] at hn
      rcases List.mem_append.mp hn with hn | hn
      · have hocc : A.1 n.1 ≠ none := by
          rw [hAv, grow_of_mem (ρ.nodup.sublist ((List.take_sublist _ _).map _)) hn]
          simp
        obtain ⟨h1, h2⟩ := halo hcore hAp (by omega) hkN hnoneA hocc
        exact hbox n.1 h1 h2
      · rw [List.mem_singleton] at hn
        subst hn
        exact hbox (ps ρ.path t) (le_of_eq ha0) (fun _ => ha1)
  · rw [htake, lastN_concat]
    exact le_of_blk_ge (le_of_eq ha0.symm)

/-- **Activation-record properties** (item 1): odd length at most `m`, pairwise distinct
heights in `[0, m)`, west-side tile types in `S.tileSet`. -/
theorem record_props (htemp : S.TemperatureOne) {ρ : SeedRoute S} {k t : ℕ}
    (hk2 : 2 ≤ k) (hkN : k ≤ N + 1) (hact : IsActivation R ρ k t) :
    (activationRecord m ρ k t).length % 2 = 1 ∧
    (activationRecord m ρ k t).length ≤ m ∧
    ((activationRecord m ρ k t).map Prod.fst).Nodup ∧
    (∀ e ∈ activationRecord m ρ k t, 0 ≤ e.1 ∧ e.1 < scaleInt m) ∧
    (∀ e ∈ activationRecord m ρ k t, e.2 ∈ S.tileSet) := by
  obtain ⟨hconf, hroot, hlast⟩ := activation_confine hcore htemp hk2 hkN hact
  have hpar := events_parity (scaleInt m * k) (ρ.path.take (t + 1)) ρ.root
  rw [if_neg (not_le.mpr hroot), if_pos hlast] at hpar
  have hnd := events_nodup S.glue.interactionLaw (scaleInt m * k) (ρ.path.take (t + 1)) ρ.root
    (plp_take ρ.chain _) (ρ.nodup_root _)
  have hy : ∀ e ∈ activationRecord m ρ k t, 0 ≤ e.1 ∧ e.1 < scaleInt m := by
    intro e he
    obtain ⟨n, hn, hx, hny⟩ := events_heights _ _ _ e he
    rw [← hny]
    exact (hconf n hn).2 hx
  refine ⟨by simpa using hpar, ?_, hnd, hy, ?_⟩
  · -- distinct heights in `[0, m)`
    have hnd' : (((activationRecord m ρ k t).map Prod.fst).map Int.toNat).Nodup := by
      refine hnd.map_on fun a ha b hb hab => ?_
      obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp ha
      obtain ⟨eb, heb, rfl⟩ := List.mem_map.mp hb
      have h1 := (hy ea hea).1
      have h2 := (hy eb heb).1
      omega
    have hsub : (((activationRecord m ρ k t).map Prod.fst).map Int.toNat).toFinset ⊆
        Finset.range m := by
      intro x hx
      rw [List.mem_toFinset] at hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      have := (hy e he).2
      have hm := m.pos
      rw [Finset.mem_range]
      simp only [scaleInt] at this
      omega
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd', Finset.card_range, List.length_map,
      List.length_map] at this
    exact this
  · intro e he
    obtain ⟨n, hn, hne⟩ := events_types _ _ _ e he
    rw [hne]
    rcases List.mem_cons.mp hn with rfl | hn
    · exact S.seed_usesOnly _ _ ρ.root_seed
    · exact ρ.inventory n ((List.take_sublist _ _).subset hn)

/-- **ACTIVATION-RECORD CROSS** (item 2).  Equal activation records at different columns
`k, k' ∈ [2, N + 1]` (along any two seed routes) contradict the production core. -/
theorem record_cross (htemp : S.TemperatureOne) (ρ ρ' : SeedRoute S) {k k' t t' : ℕ}
    (hk2 : 2 ≤ k) (hkN : k ≤ N + 1) (hk2' : 2 ≤ k') (hkN' : k' ≤ N + 1) (hne : k ≠ k')
    (hact : IsActivation R ρ k t) (hact' : IsActivation R ρ' k' t')
    (heq : activationRecord m ρ k t = activationRecord m ρ' k' t') : False := by
  obtain ⟨-, hroot, -⟩ := activation_confine hcore htemp hk2 hkN hact
  obtain ⟨-, hroot', -⟩ := activation_confine hcore htemp hk2' hkN' hact'
  set X := scaleInt m * k with hX
  set X' := scaleInt m * k' with hX'
  have hk2'' : (2 : ℤ) ≤ k' := by exact_mod_cast hk2'
  have h2m' := two_mul_le (m := m) hk2''
  have hk2k : (2 : ℤ) ≤ k := by exact_mod_cast hk2
  have h2m := two_mul_le (m := m) hk2k
  set D := ρ.path.take (t + 1) with hD
  set Rr := ρ'.path.take (t' + 1) with hRr
  have hDnd : (D.map Prod.fst).Nodup := ρ.nodup.sublist ((List.take_sublist _ _).map _)
  have hRnd : (Rr.map Prod.fst).Nodup := ρ'.nodup.sublist ((List.take_sublist _ _).map _)
  obtain ⟨i1, i2, i3, i4⟩ := splice_spec S.glue.interactionLaw X X' Rr ρ.root D ρ'.root ρ'.root
    (plp_take ρ.chain _) (plp_take ρ'.chain _) hDnd hRnd heq (Or.inl ⟨hroot, hroot', rfl⟩)
  set W := splice X X' ![X' - X, 0] ρ.root D ρ'.root Rr with hW
  -- replay the splice from the seed
  obtain ⟨F, hF, hFv⟩ := replay_grow S htemp S.seedState ρ'.root W ρ'.root_seed i1 i2
    (by
      intro n hn
      rcases i3 n hn with ⟨h1, -⟩ | ⟨d, hd, -, rfl⟩
      · exact ρ'.inventory n ((List.take_sublist _ _).subset h1)
      · exact ρ.inventory d ((List.take_sublist _ _).subset hd))
    (by
      intro n hn
      rcases i3 n hn with ⟨h1, -⟩ | ⟨d, hd, hdx, rfl⟩
      · exact ρ'.off_seed n ((List.take_sublist _ _).subset h1)
      · by_contra hc
        have h1 := seed_west hcore hc
        rw [tr_x] at h1
        linarith)
  have hFp : S.Producible F := Or.inl hF
  -- the donor decodes `lval k`
  obtain ⟨A, hA, hAv⟩ := ρ.prefix htemp (t + 1)
  have hAp : S.Producible A := Or.inl hA
  obtain ⟨t0, ht0⟩ := Option.ne_none_iff_exists'.mp hact.2.2
  have hAt0 : R.decode (extract m A.1 (FlippedL.lpos N k)) = some t0 := by rw [hAv]; exact ht0
  have htk := img_val hcore hAp hAt0
  -- block `(k', 0)` of the splice carries the donor content of block `(k, 0)`
  obtain ⟨w, hw⟩ : ∃ w : Pos, w = ![(k' : ℤ) - k, 0] := ⟨_, rfl⟩
  have hsv : scaleVector m w = ![X' - X, 0] := by
    apply pos_ext
    · simp only [scaleVector, hw, vec2_zero, hX, hX']
      ring
    · simp [scaleVector, hw]
  have hlposT : FlippedL.lpos N k' = Position.translate w (FlippedL.lpos N k) := by
    rw [FlippedL.lpos_of_le N hkN', FlippedL.lpos_of_le N hkN]
    apply pos_ext <;> simp [hw]
  have hext : extract m F.1 (FlippedL.lpos N k') = extract m A.1 (FlippedL.lpos N k) := by
    rw [hlposT, ← extract_translate_scale m w (FlippedL.lpos N k) A.1]
    apply extract_eq_of_eq_on_cells
    intro p hp
    rw [mem_cells_iff] at hp
    obtain ⟨p0, rfl⟩ : ∃ p0, p = Position.translate (scaleVector m w) p0 :=
      ⟨_, (Position.translate_neg_left _ p).symm⟩
    rw [blockIndex_translate_scale] at hp
    have hb0 : blockIndex m p0 = FlippedL.lpos N k := Position.translate_injective w hp
    have hp0x : X ≤ p0 0 := by
      have := congrFun hb0 0
      rw [FlippedL.lpos_of_le N hkN, vec2_zero] at this
      exact le_of_blk_ge (le_of_eq this.symm)
    rw [Configuration.translate_apply, hFv, hAv, hsv]
    by_cases hmem : p0 ∈ D.map Prod.fst
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hmem
      rw [grow_of_mem hDnd hd]
      exact grow_of_mem i2 (i4 d hd hp0x)
    · rw [grow_of_not_mem hmem]
      have hs0 : S.seed p0 = none := by
        by_contra hc
        have := seed_west hcore hc
        linarith
      have hnotW : Position.translate ![X' - X, 0] p0 ∉ W.map Prod.fst := by
        intro h
        obtain ⟨n, hn, he⟩ := List.mem_map.mp h
        rcases i3 n hn with ⟨-, hnx⟩ | ⟨d, hd, -, rfl⟩
        · have := congrFun he 0
          simp only [Position.translate_apply, vec2_zero] at this
          omega
        · exact hmem (List.mem_map.mpr ⟨d, hd, Position.translate_injective _ he⟩)
      rw [grow_of_not_mem hnotW, hs0]
      by_contra hc
      have h1 := seed_west hcore hc
      simp only [Position.translate_apply, vec2_zero] at h1
      linarith
  have hFt0 : R.decode (extract m F.1 (FlippedL.lpos N k')) = some t0 := by
    rw [hext]
    exact hAt0
  have htk' := img_val hcore hFp hFt0
  exact hne (FlippedL.lval_injective N hkN hkN' (htk.symm.trans htk'))

/-- **The full route.**  Completeness at the `T_N` prefix with a column tile gives a seed route
whose full growth decodes every column `≤ N + 1`. -/
theorem exists_full_route (htemp : S.TemperatureOne) (hN1 : 1 ≤ N) :
    ∃ ρ : SeedRoute S, ∀ k, k ≤ N + 1 →
      R.decode (extract m (grow S.seed ρ.path) (FlippedL.lpos N k)) ≠ none := by
  classical
  obtain ⟨τ, hτ, -, -, -, hcol⟩ := FlippedL.exists_prefix_state.{u} N
  obtain ⟨α, hα, himg⟩ := hcore.complete τ hτ
  have hdec : R.decode (extract m α.1 (FlippedL.columnPos N)) =
      some (FlippedL.columnTile.{u} N) := by
    have := congrFun himg (FlippedL.columnPos N)
    rw [Representation.represented_apply, SliceEmbedding.sameDimension_embed] at this
    rw [this]
    exact hcol
  have hEU : R.decode Configuration.empty = none := empty_undefined hcore
  have hocc : OccupiedBlock m α.1 (FlippedL.columnPos N) := by
    by_contra h
    rw [extract_eq_empty_of_not_occupiedBlock h, hEU] at hdec
    cases hdec
  obtain ⟨cell, hcell, hcellα⟩ := (occupiedBlock_iff_exists_physical α.1 _).mp hocc
  have hcb : blockIndex m cell = FlippedL.columnPos N := (mem_cells_iff m _ cell).mp hcell
  have hcb0 : blockIndex m cell 0 = (N : ℤ) + 1 := by
    have := congrFun hcb 0
    rwa [FlippedL.columnPos, vec2_zero] at this
  have hcs : S.seed cell = none := by
    by_contra h
    have := (halo hcore S.seed_producible le_rfl (by omega)
      (seed_image_none hcore le_rfl) h).1
    omega
  obtain ⟨root, H, hroot, hch, hnd, hinv, hvac, n0, hn0, hn0p⟩ :=
    seed_path S htemp hα hcellα hcs
  let ρ : SeedRoute S := ⟨root, H, hroot, hch, hnd, hinv, hvac⟩
  refine ⟨ρ, ?_⟩
  obtain ⟨F, hF, hFv⟩ := ρ.prefix htemp H.length
  have hFv' : F.1 = grow S.seed H := by rw [hFv]; exact congrArg _ (List.take_length)
  have hcellF : F.1 cell = some n0.2 := by
    rw [hFv', ← hn0p]
    exact grow_of_mem hnd hn0
  have hoccF : OccupiedBlock m F.1 (FlippedL.columnPos N) :=
    (occupiedBlock_iff_exists_physical _ _).mpr
      ⟨cell, hcell, by
        show F.1 cell ≠ none
        rw [hcellF]
        simp⟩
  obtain ⟨q, hq, hface⟩ := MapsCleanlyTo.nearRepresented_of_occupiedBlock
    (hcore.clean _ (Or.inl hF)) (FlippedL.columnPos_ne_origin N) hoccF
  rw [SliceEmbedding.sameDimension_embed] at hface
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hq
  have ht' : R.decode (extract m F.1 q) = some t := by simpa using ht
  obtain ⟨n, rfl⟩ := img_lpos hcore (Or.inl hF) ht'
  have hn : N + 1 ≤ n := by
    rcases FlippedL.lpos_coords N n with ⟨a, b, c⟩ | ⟨a, _, _⟩
    · rcases hface with heq | ⟨e, he⟩
      · have := congrFun heq 1
        rw [c, FlippedL.columnPos, vec2_one] at this
        omega
      · have h0 := congrFun he 0
        have h1 := congrFun he 1
        simp only [Position.translate_apply] at h0 h1
        rw [b, FlippedL.columnPos, vec2_zero] at h0
        rw [c, FlippedL.columnPos, vec2_one] at h1
        rcases dir_cases e with rfl | rfl | rfl | rfl <;>
          simp only [east_step_zero, east_step_one, west_step_zero, west_step_one,
            north_step_zero, north_step_one, south_step_zero, south_step_one] at h0 h1 <;>
          omega
    · omega
  intro k hk
  rw [← hFv']
  exact img_occ_le hcore (Or.inl hF) (by rw [ht']; simp) (by omega : k ≤ n)

/-- Every column `k ∈ [1, N + 1]` decoded by the full route has an activation index. -/
theorem exists_activation {ρ : SeedRoute S} {k : ℕ} (hk1 : 1 ≤ k)
    (hfin : R.decode (extract m (grow S.seed ρ.path) (FlippedL.lpos N k)) ≠ none) :
    ∃ t, IsActivation R ρ k t := by
  classical
  have hex : ∃ t, R.decode (extract m (grow S.seed (ρ.path.take t)) (FlippedL.lpos N k)) ≠
      none := ⟨ρ.path.length, by rw [List.take_length]; exact hfin⟩
  have hTspec := Nat.find_spec hex
  have hTmin : ∀ t < Nat.find hex,
      R.decode (extract m (grow S.seed (ρ.path.take t)) (FlippedL.lpos N k)) = none :=
    fun t ht => by simpa using Nat.find_min hex ht
  generalize Nat.find hex = T at hTspec hTmin
  have hT0 : T ≠ 0 := by
    rintro rfl
    exact hTspec (seed_image_none hcore hk1)
  obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  have hnone := hTmin t (by omega)
  refine ⟨t, ?_, hnone, hTspec⟩
  by_contra hc
  apply hTspec
  rw [List.take_of_length_le (by omega)]
  rw [List.take_of_length_le (by omega)] at hnone
  exact hnone

end Record

/-! ## 4. Counting records: THEOREM A -/

/-- `C_m(q) = ∑_{s odd, s ≤ m} m!/(m - s)! q^s`, the number of possible activation records. -/
def recordBound (m q : ℕ) : ℕ :=
  ∑ s ∈ (Finset.range (m + 1)).filter (fun s => s % 2 = 1), m.descFactorial s * q ^ s

section Count

open scoped Classical in
/-- All lists of odd length `s ≤ m` with distinct heights in `[0, m)` and entries from `T`. -/
noncomputable def recordSet {τ : Type*} (m : ℕ) (T : Finset τ) : Finset (List (ℤ × τ)) :=
  ((Finset.range (m + 1)).filter (fun s => s % 2 = 1)).biUnion fun s =>
    (Finset.univ : Finset ((Fin s ↪ Fin m) × (Fin s → T))).image
      fun eg => List.ofFn fun i => (((eg.1 i : ℕ) : ℤ), (eg.2 i).1)

theorem card_recordSet {τ : Type*} (m : ℕ) (T : Finset τ) :
    (recordSet m T).card ≤ recordBound m T.card := by
  classical
  unfold recordSet recordBound
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => ?_)
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]

theorem mem_recordSet {τ : Type*} {m : ℕ} {T : Finset τ} (L : List (ℤ × τ))
    (hodd : L.length % 2 = 1) (hlen : L.length ≤ m) (hnd : (L.map Prod.fst).Nodup)
    (hy : ∀ e ∈ L, 0 ≤ e.1 ∧ e.1 < m) (hT : ∀ e ∈ L, e.2 ∈ T) : L ∈ recordSet m T := by
  classical
  unfold recordSet
  rw [Finset.mem_biUnion]
  refine ⟨L.length, by rw [Finset.mem_filter, Finset.mem_range]; omega, ?_⟩
  rw [Finset.mem_image]
  have hyi : ∀ i : Fin L.length, 0 ≤ (L[i.1]'i.2).1 ∧ (L[i.1]'i.2).1 < m :=
    fun i => hy _ (List.getElem_mem _)
  let e : Fin L.length ↪ Fin m :=
    ⟨fun i => ⟨((L[i.1]'i.2).1).toNat, by have := hyi i; omega⟩, by
      intro i j hij
      simp only [Fin.mk.injEq] at hij
      have h1 := hyi i
      have h2 := hyi j
      have hval : (L.map Prod.fst)[i.1]'(by simp) = (L.map Prod.fst)[j.1]'(by simp) := by
        simp only [List.getElem_map]
        omega
      exact Fin.ext ((hnd.getElem_inj_iff).mp hval)⟩
  let g : Fin L.length → T := fun i => ⟨(L[i.1]'i.2).2, hT _ (List.getElem_mem _)⟩
  refine ⟨(e, g), Finset.mem_univ _, ?_⟩
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_ofFn]
  apply Prod.ext
  · exact Int.toNat_of_nonneg (hy _ (List.getElem_mem h2)).1
  · rfl

end Count

section TheoremA

variable {Label : Type v} [DecidableEq Label] {S : System 2 Label} {N : ℕ} {m : ℕ+}
  {R : Representation 2 2 m (TileType 2 (GluePort Label))
    (TileType 2 (GluePort (FlippedL.Label.{u} N)))}
  (hcore : Simulation.ProductionCore R (SliceEmbedding.sameDimension 2) S
    (FlippedL.system.{u} N))

include hcore

/-- **THEOREM A.**  A production core of `S` against `T_N` at block size `m` forces
`N ≤ C_m(q)`, `q = |S.tileSet|`. -/
theorem theorem_A (htemp : S.TemperatureOne) : N ≤ recordBound m S.tileSet.card := by
  classical
  rcases Nat.eq_zero_or_pos N with hN0 | hN1
  · rw [hN0]
    exact Nat.zero_le _
  obtain ⟨ρ, hfin⟩ := exists_full_route hcore htemp hN1
  have hact : ∀ k, 2 ≤ k → k ≤ N + 1 → ∃ t, IsActivation R ρ k t := fun k hk2 hkN =>
    exists_activation hcore (by omega) (hfin k hkN)
  choose! t ht using hact
  have hcard := Finset.card_le_card_of_injOn (fun k => activationRecord m ρ k (t k))
    (s := Finset.Icc 2 (N + 1)) (t := recordSet (m : ℕ) S.tileSet)
    (by
      intro k hk
      rw [Finset.coe_Icc, Set.mem_Icc] at hk
      obtain ⟨h1, h2, h3, h4, h5⟩ := record_props hcore htemp hk.1 hk.2 (ht k hk.1 hk.2)
      exact mem_recordSet _ h1 h2 h3 h4 h5)
    (by
      intro k hk k' hk' heq
      rw [Finset.coe_Icc, Set.mem_Icc] at hk hk'
      by_contra hne
      exact record_cross hcore htemp ρ ρ hk.1 hk.2 hk'.1 hk'.2 hne (ht k hk.1 hk.2)
        (ht k' hk'.1 hk'.2) heq)
  simp only [Nat.card_Icc] at hcard
  have := card_recordSet (m : ℕ) S.tileSet
  omega

end TheoremA

/-- THEOREM A, contrapositive form: no production core once `C_m(q) < N`. -/
theorem no_productionCore_of_lt_C {Label : Type v} [DecidableEq Label] (S : System 2 Label)
    (htemp : S.TemperatureOne) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hC : recordBound m S.tileSet.card < N) :
    ¬ Simulation.ProductionCore R (SliceEmbedding.sameDimension 2) S
      (FlippedL.system.{u} N) := fun hcore => by
  have := theorem_A hcore htemp
  omega

/-- THEOREM A for the node's `EquivalentProductions`. -/
theorem no_equivalentProductions_of_lt_C {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hC : recordBound m S.tileSet.card < N) :
    ¬ Simulation.EquivalentProductions R (SliceEmbedding.sameDimension 2) S
      (FlippedL.system.{u} N) :=
  fun h => no_productionCore_of_lt_C S htemp N m R hC h.productionCore

set_option linter.unusedVariables false in
/-- `MW17.section6_blocker` with its exact hypotheses plus `C_m(q) < N`: the hypotheses are
inconsistent, so the conclusion holds. -/
theorem section6_blocker_of_lt_C {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (hC : recordBound m S.tileSet.card < N) :
    ∃ α : S.State, S.Producible α ∧ (∀ p ∈ α.1.support, p 1 ≠ hHeight m) ∧
      ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1 :=
  absurd hEP (no_equivalentProductions_of_lt_C S htemp N m R hC)

/-- Consistency with M2: at `m = 2` THEOREM A is `N ≤ 2q`. -/
theorem recordBound_two (q : ℕ) : recordBound 2 q = 2 * q := by
  simp [recordBound, Finset.sum_filter, Finset.sum_range_succ, Nat.descFactorial]

theorem recordBound_three (q : ℕ) : recordBound 3 q = 3 * q + 6 * q ^ 3 := by
  simp [recordBound, Finset.sum_filter, Finset.sum_range_succ, Nat.descFactorial]

/-- At `m = 3` THEOREM A alone settles `q ≤ 2`: `C_3(q) = 3q + 6q^3 < 20(q + 1)`. -/
theorem section6_blocker_m_three_q_le_two {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N)
    (R : Tile.Blocks.Representation 2 2 3 (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (hq : S.tileSet.card ≤ 2) :
    ∃ α : S.State, S.Producible α ∧ (∀ p ∈ α.1.support, p 1 ≠ hHeight 3) ∧
      ∀ P : List (PTile Label), HSuccessful S 3 P → ConflictsWith P α.1 := by
  refine section6_blocker_of_lt_C S htemp N hN 3 R hEP ?_
  have h3 : ((3 : ℕ+) : ℕ) = 3 := rfl
  rw [h3, recordBound_three]
  interval_cases h : S.tileSet.card <;> omega

end MW17

#print axioms MW17.splice_spec
#print axioms MW17.record_props
#print axioms MW17.record_cross
#print axioms MW17.theorem_A
#print axioms MW17.section6_blocker_of_lt_C
#print axioms MW17.section6_blocker_m_three_q_le_two

end

/- Original source header (imports hoisted):
import lemmas.Alive
import lemmas.ActivationRecord
-/
/- Source module: lemmas.Term -/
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

variable {Label : Type v} [DecidableEq Label]

/-- `seed_path`, also recording that the route consists of tiles of `α`. -/
theorem seed_path_in (S : System 2 Label) (htemp : S.TemperatureOne) {α : S.State}
    (hα : S.Producible α) {p : Pos} (hp : α.1 p ≠ none) (hps : S.seed p = none) :
    ∃ (root : PTile Label) (H : List (PTile Label)), S.seed root.1 = some root.2 ∧
      PositiveLabeledPath S.glue.interactionLaw root H ∧ (H.map Prod.fst).Nodup ∧
      (∀ n ∈ H, n.2 ∈ S.tileSet) ∧ (∀ n ∈ H, S.seed n.1 = none) ∧
      (∀ n ∈ H, α.1 n.1 = some n.2) ∧ ∃ n ∈ H, n.1 = p := by
  have hsub : Configuration.IsSubconfiguration S.seed α.1 :=
    System.Produces.isSubconfiguration S hα
  obtain ⟨r, hr, ⟨⟨wk, hwk⟩⟩⟩ := System.Produces.seedBondPath S htemp hα hp
  obtain ⟨t0, ht0⟩ := Option.ne_none_iff_exists'.mp hr
  have hαr : α.1 r = some t0 := hsub r t0 ht0
  have hαr' : α.1 r ≠ none := by rw [hαr]; simp
  obtain ⟨hch, hocc, hlast⟩ := walk_chain S.glue α.1 wk hαr'
  have htA : tA α.1 r = t0 := by simp [tA, hαr]
  have hmemL : ∀ n ∈ wk.support.tail.map (fun c => (c, tA α.1 c)),
      n.1 ∈ wk.support ∧ n.2 = tA α.1 n.1 := by
    intro n hn
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
    exact ⟨List.mem_of_mem_tail hc, rfl⟩
  have hcomp : ∀ n ∈ wk.support.tail.map (fun c => (c, tA α.1 c)),
      ∀ t, S.seed n.1 = some t → t = n.2 := by
    intro n hn t ht
    obtain ⟨h1, h2⟩ := hmemL n hn
    have := hsub _ t ht
    rw [tA_spec (hocc _ h1)] at this
    rw [h2]
    exact (Option.some.inj this).symm
  have hrootσ : S.seed (r, tA α.1 r).1 = some (r, tA α.1 r).2 := by
    rw [htA]
    exact ht0
  have hmapL : (wk.support.tail.map (fun c => (c, tA α.1 c))).map Prod.fst =
      wk.support.tail := by
    simp [List.map_map, Function.comp_def]
  have hndL : ((wk.support.tail.map (fun c => (c, tA α.1 c))).map Prod.fst).Nodup := by
    rw [hmapL]
    exact hwk.support_nodup.sublist (List.tail_sublist _)
  obtain ⟨root, H, h1, h2, h3, h4, h5⟩ : ∃ (root : PTile Label) (H : List (PTile Label)),
      S.seed root.1 = some root.2 ∧ PositiveLabeledPath S.glue.interactionLaw root H ∧
      H.Sublist (wk.support.tail.map (fun c => (c, tA α.1 c))) ∧
      (∀ n ∈ H, S.seed n.1 = none) ∧
      lastN root H = lastN (r, tA α.1 r) (wk.support.tail.map (fun c => (c, tA α.1 c))) := by
    rcases trim S.seed _ _ hch hcomp with h | h
    · exact h
    · exact ⟨_, _, hrootσ, hch, List.Sublist.refl _, h, rfl⟩
  refine ⟨root, H, h1, h2, hndL.sublist (h3.map _), ?_, h4, ?_, ?_⟩
  · intro n hn
    obtain ⟨hs, he⟩ := hmemL n (h3.subset hn)
    rw [he]
    exact α.2.1 _ _ (tA_spec (hocc _ hs))
  · intro n hn
    obtain ⟨hs, he⟩ := hmemL n (h3.subset hn)
    rw [he]
    exact tA_spec (hocc _ hs)
  · rw [hlast] at h5
    rcases lastN_mem_or root H with h | h
    · exfalso
      rw [h] at h5
      rw [h5] at h1
      rw [hps] at h1
      cases h1
    · exact ⟨_, h, by rw [h5]⟩

omit [DecidableEq Label] in
theorem tl_take {H : List (PTile Label)} {j k : ℕ} (hjk : j < k) (hj : j < H.length) :
    tl (H.take k) j = tl H j := by
  rw [tl_eq (by simp; omega), tl_eq hj]
  simp [List.getElem_take]

variable {S : System 2 Label} {N : ℕ} {m : ℕ+}
  {R : Representation 2 2 m (TileType 2 (GluePort Label))
    (TileType 2 (GluePort (FlippedL.Label.{u} N)))}
  (hcore : Simulation.ProductionCore R (SliceEmbedding.sameDimension 2) S
    (FlippedL.system.{u} N))

include hcore

/-- **The seed lies low**: seed tiles are in block rows `≤ 1`, so below `y = 2m`. -/
theorem seed_low {c : Pos} (hc : S.seed c ≠ none) : c 1 < 2 * scaleInt m := by
  have hrow : blockIndex m c 1 ≤ 1 := by
    have hocc : OccupiedBlock m S.seed (blockIndex m c) :=
      (occupiedBlock_iff_exists_physical S.seed _).mpr ⟨c, (mem_cells_iff m _ c).mpr rfl, hc⟩
    by_cases hb : blockIndex m c = Position.origin
    · rw [hb]
      simp only [Position.origin_apply]
      omega
    · obtain ⟨q, hq, hface⟩ := MapsCleanlyTo.nearRepresented_of_occupiedBlock
        (hcore.clean S.seedState S.seed_producible) hb hocc
      rw [SliceEmbedding.sameDimension_embed] at hface
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hq
      obtain ⟨n, hn, rfl⟩ := img_lt hcore S.seed_producible (seed_image_none hcore le_rfl)
        (q := q) (t := t) (by simpa using ht)
      obtain rfl : n = 0 := by omega
      rw [FlippedL.lpos_zero] at hface
      rcases hface with heq | ⟨e, he⟩
      · rw [heq]
        simp only [Position.origin_apply]
        omega
      · have h1 := congrFun he 1
        simp only [Position.translate_apply, Position.origin_apply] at h1
        rcases dir_cases e with rfl | rfl | rfl | rfl <;>
          simp only [east_step_one, west_step_one, north_step_one, south_step_one] at h1 <;>
          omega
  have := lt_of_blk_le (k := 1) hrow
  rw [mul_one] at this
  omega

end Routes

/-! ## 3. TERM2

The two headlines live in `MW17.Proofs` so that they can be compared by `type_of%` with the
stubs `MW17.term2_no_low_terminal` and `MW17.term1_terminal_extension_low` of `Theorems/`. -/

namespace Proofs

set_option linter.unusedVariables false in
/-- **TERM2.**  Under the fixed-target setup no producible terminal simulator assembly lies
entirely below height `h = 10m`. -/
theorem term2_no_low_terminal.{u', v'} {Label : Type v'} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u'} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u'} N))
    (β : S.State) (hβ : S.Producible β) (hterm : S.Terminal β) :
    ∃ p ∈ β.1.support, hHeight m ≤ p 1 := by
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
  have hocc : OccupiedBlock m β.1 ![(N : ℤ) + 1, 10] := by
    by_contra h
    rw [extract_eq_empty_of_not_occupiedBlock h, empty_undefined hcore] at hdec
    exact hdec rfl
  obtain ⟨c, hc, hcβ⟩ := (occupiedBlock_iff_exists_physical β.1 _).mp hocc
  have hcb := congrFun ((mem_cells_iff m _ c).mp hc) 1
  rw [vec2_one] at hcb
  have := le_of_blk_ge (k := 10) (le_of_eq hcb.symm)
  refine ⟨c, hcβ, ?_⟩
  show 10 * scaleInt m ≤ c 1
  linarith

/-! ## 4. TERM1 -/

set_option linter.unusedVariables false in
/-- **TERM1.**  A producible assembly with no tile at height `h` that conflicts with every
h-successful path has a producible terminal extension with no tile at height `≥ h`. -/
theorem term1_terminal_extension_low.{u', v'} {Label : Type v'} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u'} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u'} N))
    (α : S.State) (hα : S.Producible α)
    (hlow : ∀ p ∈ α.1.support, p 1 ≠ hHeight m)
    (hblock : ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1) :
    ∃ β : S.State, S.Producible β ∧ S.Terminal β ∧
      Tile.Configuration.IsSubconfiguration α.1 β.1 ∧ ∀ p ∈ β.1.support, p 1 < hHeight m := by
  classical
  have hcore := hEP.productionCore
  have hh : hHeight m = 10 * scaleInt m := rfl
  have hM := scaleInt_pos m
  obtain ⟨β, hαβ, hterm⟩ := S.exists_terminalExtension α
  have hβ : S.Producible β := System.Produces.trans S hα hαβ
  have hsub : Configuration.IsSubconfiguration α.1 β.1 :=
    System.Produces.isSubconfiguration S hαβ
  refine ⟨β, hβ, hterm, hsub, fun p hp => ?_⟩
  by_contra hge
  rw [not_lt] at hge
  have hps : S.seed p = none := by
    by_contra hc
    have := seed_low hcore hc
    omega
  obtain ⟨root, H, hroot, hch, hnd, hinv, hvac, hin, n0, hn0, hn0p⟩ :=
    seed_path_in S htemp hβ hp hps
  -- the first tile of the route at height `≥ h`
  have hex : ∃ i, i < H.length ∧ hHeight m ≤ ps H i 1 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hn0
    refine ⟨i, hi, ?_⟩
    rw [ps, tl_eq hi, hn0p]
    exact hge
  have hspec := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, ps H j 1 < hHeight m := by
    intro j hj
    have := Nat.find_min hex hj
    have hjl : j < H.length := by omega
    by_contra hc
    exact this ⟨hjl, not_lt.mp hc⟩
  generalize Nat.find hex = i at hspec hmin
  obtain ⟨hiH, hyi⟩ := hspec
  -- that tile has height exactly `h`
  have hroot_low : root.1 1 < 2 * scaleInt m := seed_low hcore (by rw [hroot]; simp)
  have hyeq : ps H i 1 = hHeight m := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have hstep : PositiveRouteStep S.glue.interactionLaw root (tl H 0) := by
        cases H with
        | nil => simp at hiH
        | cons a rest =>
            cases hch with
            | cons hs _ => exact hs
      have hy0 : hHeight m ≤ (tl H 0).1 1 := hyi
      rcases adj_coords hstep with h1 | h1 | h1 | h1 <;>
        · show (tl H 0).1 1 = _
          omega
    · have hstep := plp_step hch (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at hstep
      have hprev := hmin (i - 1) (by omega)
      rcases adj_coords hstep with h1 | h1 | h1 | h1 <;>
        · show (tl H i).1 1 = _
          have : (tl H (i - 1)).1 1 < hHeight m := hprev
          have : hHeight m ≤ (tl H i).1 1 := hyi
          omega
  -- the cut route is h-successful
  set P := H.take (i + 1) with hP
  have hPlen : P.length = i + 1 := by rw [hP, List.length_take]; omega
  have hPsub : P.Sublist H := List.take_sublist _ _
  have hPnd : (P.map Prod.fst).Nodup := hnd.sublist (hPsub.map _)
  have hPch : PositiveLabeledPath S.glue.interactionLaw root P := plp_take hch _
  have hHS : HSuccessful S m P := by
    refine ⟨⟨⟨fun j hj => plp_step hPch j hj, fun a b ha hb hab => ps_inj hPnd ha hb hab⟩,
      ?_, fun a ha => hvac a (hPsub.subset ha), ?_, fun a ha => hinv a (hPsub.subset ha)⟩, ?_⟩
    · intro h
      rw [h] at hPlen
      simp at hPlen
    · rcases hPc : P with _ | ⟨a, rest⟩
      · rw [hPc] at hPlen
        simp at hPlen
      · rw [hPc] at hPch
        cases hPch with
        | cons hs _ => exact ⟨root.1, root.2, hroot, hs⟩
    · intro j hj
      rw [hPlen] at hj
      have hpj : ps P j = ps H j := by
        show (tl P j).1 = (tl H j).1
        rw [hP, tl_take (by omega) (by omega)]
      rw [hpj, hPlen]
      constructor
      · intro hjy
        by_contra hne
        have := hmin j (by omega)
        omega
      · intro hji
        obtain rfl : j = i := by omega
        exact hyeq
  -- its tiles are tiles of `β ⊇ α`, so it does not conflict with `α`
  obtain ⟨a, ha, t, hαa, hne⟩ := hblock P hHS
  have h1 := hsub a.1 t hαa
  rw [hin a (hPsub.subset ha)] at h1
  exact hne (Option.some.inj h1).symm

end Proofs

end MW17

#print axioms MW17.FlippedL.terminal_full_all
#print axioms MW17.seed_low
#print axioms MW17.Proofs.term2_no_low_terminal
#print axioms MW17.Proofs.term1_terminal_extension_low

end

/- Original source header (imports hoisted):
import Lemmas.ShapeFacts
import lemmas.Term
import lemmas.Z3Zone
import lemmas.WholeSeedCage
-/
/- Source module: Lemmas.ShapeFactsOfEP -/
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

/- Original source header (imports hoisted):
import Definitions.Def_MW17_defs
import lemmas.RepLemma58
import Lemmas.ShapeFactsOfEP
-/
/- Source module: Theorems.REP_Lemma58 -/
section
set_option autoImplicit false


namespace MW17

/-- **Lemma 5.8, repaired** (PLAN §3 row REP; F r01 §3.7; MW17 L1196-1206): for an
h-successful path whose visible glue on `ℓ` (abscissa `|S|(3m+1) + 2m + 3/2`) is in `V^s_P`,
there are `v < i < j` with the properties recorded in `Lemma58Pair`. -/
theorem lemma_5_8.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (P : List (PTile Label)) (hP : HSuccessful S m P)
    (s : Side) (hvis : VisibleOnEllIn S m P s) :
    ∃ i j, Lemma58Pair S m P s i j :=
  Rep58.lemma_5_8_proof S htemp N hN m
    (MW17.shapeFacts_of_equivalentProductions S htemp N hN m R hEP) P hP s hvis

end MW17

end

open MW17

/-- **Lemma 5.8, repaired** (PLAN §3 row REP; F r01 §3.7; MW17 L1196-1206): for an
h-successful path whose visible glue on `ℓ` (abscissa `|S|(3m+1) + 2m + 3/2`) is in `V^s_P`,
there are `v < i < j` with the properties recorded in `Lemma58Pair`. -/
theorem solution.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (P : List (PTile Label)) (hP : HSuccessful S m P)
    (s : Side) (hvis : VisibleOnEllIn S m P s) :
    ∃ i j, Lemma58Pair S m P s i j := by
  exact MW17.lemma_5_8.{u, v} S htemp N hN m R hEP P hP s hvis
