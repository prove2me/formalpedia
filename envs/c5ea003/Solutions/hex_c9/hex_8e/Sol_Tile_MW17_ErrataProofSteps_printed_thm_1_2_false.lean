-- Prove2me | solution 1 for Tile.MW17.ErrataProofSteps.printed_thm_1_2_false
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-21T23:06:23.295606+00:00
-- url     : https://prove2.me/submissions/470f186a-f993-40e2-8da7-7b447e2b05c5

import Definitions.hex_6a.hex_1e.Def_MW17_shape
import Definitions.hex_e1.hex_e8.Def_MW17_defs
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.IntervalCases
import Definitions.hex_be.hex_0a.Def_Tile_Geometry_Grid_r3
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Defs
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
import Definitions.hex_5c.hex_17.Def_Tile_ATAM_FiniteRun_r3
import Definitions.hex_d7.hex_6e.Def_Tile_ATAM_Ancestry_r3
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Pigeonhole
import Definitions.hex_cc.hex_b6.Def_MW17_errata_thm12

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Tile.ATAM.PointwiseInvariant -/

section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- An attaching tile exhibits an occupied neighbour it bonds to positively. -/
theorem exists_supporting_neighbour (S : System d Label) {before : S.State}
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hattach : S.CanAttach before p tile) :
    ∃ (direction : Geometry.Direction d)
      (neighbour : TileType d (GluePort Label)),
      before.1 (Geometry.Position.translate direction.step p) =
        some neighbour ∧
        0 < bondStrength S.glue.interactionLaw tile neighbour direction := by
  have hpos : 0 < attachmentStrength S.glue.interactionLaw before.1 p tile :=
    lt_of_lt_of_le S.temperature_pos hattach.2.2
  rcases (attachmentStrength_pos_iff S.glue.interactionLaw before.1 p tile).mp
    hpos with ⟨direction, hside⟩
  refine ⟨direction, ?_⟩
  unfold SupportingSide contribution at hside
  cases hneighbour : before.1 (Geometry.Position.translate direction.step p) with
  | none =>
      rw [hneighbour] at hside
      exact absurd hside (by simp)
  | some neighbour =>
      refine ⟨neighbour, rfl, ?_⟩
      rw [hneighbour] at hside
      exact hside

/-- A property of occupied cells that holds throughout a state. -/
def PointwiseHolds (S : System d Label)
    (P : Geometry.Position d → TileType d (GluePort Label) → Prop)
    (state : S.State) : Prop :=
  ∀ p tile, state.1 p = some tile → P p tile

/-- One legal attachment preserves a pointwise invariant, given the step rule. -/
theorem PointwiseHolds.step (S : System d Label)
    {P : Geometry.Position d → TileType d (GluePort Label) → Prop}
    (hstep : ∀ (before : S.State) (p : Geometry.Position d)
      (tile : TileType d (GluePort Label)),
      PointwiseHolds S P before → S.CanAttach before p tile → P p tile)
    {before after : S.State} (hbefore : PointwiseHolds S P before)
    (hone : S.OneStep before after) : PointwiseHolds S P after := by
  rcases (S.oneStep_iff_exists_canAttach before after).mp hone with
    ⟨position, tile, hattach, rfl⟩
  intro q value hvalue
  rw [S.attachState_val before position tile hattach] at hvalue
  by_cases hq : q = position
  · subst hq
    rw [Configuration.place_same] at hvalue
    rw [← Option.some.inj hvalue]
    exact hstep before q tile hbefore hattach
  · rw [Configuration.place_of_ne _ _ hq] at hvalue
    exact hbefore q value hvalue

/-- Every stage of an omega run is reached from the initial state by a finite
production. -/
theorem omega_stage_finiteProduces (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) (stage : ℕ) :
    S.FiniteProduces initial (run.state stage) := by
  change Relation.ReflTransGen S.OneStep initial (run.state stage)
  induction stage with
  | zero => rw [run.start]
  | succ k ih => exact ih.tail (run.step k)

/-- A pointwise invariant survives a finite production. -/
theorem PointwiseHolds.finiteProduces (S : System d Label)
    {P : Geometry.Position d → TileType d (GluePort Label) → Prop}
    (hstep : ∀ (before : S.State) (p : Geometry.Position d)
      (tile : TileType d (GluePort Label)),
      PointwiseHolds S P before → S.CanAttach before p tile → P p tile)
    {before after : S.State} (hbefore : PointwiseHolds S P before)
    (hproduces : S.FiniteProduces before after) :
    PointwiseHolds S P after := by
  change Relation.ReflTransGen S.OneStep before after at hproduces
  induction hproduces with
  | refl => exact hbefore
  | tail _ hone ih => exact PointwiseHolds.step S hstep ih hone

/-- A pointwise invariant survives a finite-or-omega production.  The omega case
costs nothing: the limit is the pointwise union of the stages, so an occupied
cell of the limit is occupied with the same tile at some finite stage. -/
theorem PointwiseHolds.produces (S : System d Label)
    {P : Geometry.Position d → TileType d (GluePort Label) → Prop}
    (hstep : ∀ (before : S.State) (p : Geometry.Position d)
      (tile : TileType d (GluePort Label)),
      PointwiseHolds S P before → S.CanAttach before p tile → P p tile)
    {before after : S.State} (hbefore : PointwiseHolds S P before)
    (hproduces : S.Produces before after) :
    PointwiseHolds S P after := by
  rcases hproduces with hfinite | homega
  · exact PointwiseHolds.finiteProduces S hstep hbefore hfinite
  · rcases homega with ⟨run, hresult⟩
    subst after
    intro q value hvalue
    rcases (run.limitRaw_eq_some_iff S q value).mp hvalue with ⟨stage, hstage⟩
    exact PointwiseHolds.finiteProduces S hstep hbefore
      (omega_stage_finiteProduces S run stage) q value hstage

/-- The principle in the form a provenance argument uses: an invariant the seed
satisfies and one attachment preserves holds in every producible assembly. -/
theorem pointwise_of_producible (S : System d Label)
    {P : Geometry.Position d → TileType d (GluePort Label) → Prop}
    (hseed : PointwiseHolds S P S.seedState)
    (hstep : ∀ (before : S.State) (p : Geometry.Position d)
      (tile : TileType d (GluePort Label)),
      PointwiseHolds S P before → S.CanAttach before p tile → P p tile)
    {assembly : S.State} (hproducible : S.Produces S.seedState assembly) :
    PointwiseHolds S P assembly :=
  PointwiseHolds.produces S hstep hseed hproducible

end System

end ATAM

end Tile

end

/- Tile.MW17.Errata.Thm12Printed -/

section

namespace Tile.MW17.ErrataProofSteps

open Geometry ATAM

/-- The prescribed running-time bound is constantly one. -/
def printedTime (_ : ℕ) : ℕ := 1

/-- The formal space measure includes the input cells already on the tape. -/
def printedSpace (n : ℕ) : ℕ := n + 1

/-- A box large enough for both the input-space bound and the two-tile TAS. -/
def printedBox (n : ℕ) : ℕ := max 2 (printedSpace n)

namespace FastAccept

open Turing

open _root_.MW17.BoundedTM

@[simp] theorem default_state : (default : State) = State.start := rfl

/-- On every scanned symbol, write blank, enter `accept`, then halt. -/
def transition : Turing.TM0.Machine Symbol State
  | .start, _ => some (.accept, .write .blank)
  | .accept, _ => none

/-- The finite-control machine used by the counterexample. -/
def machine : Machine State where
  transition := transition
  states := {State.start, State.accept}
  supports := by
    constructor
    · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    · intro q symbol q' statement hstep hq
      cases q' <;> simp
  accepting := {State.accept}
  accepting_subset := by
    intro q hq
    simp at hq
    simp [hq]

/-- The exact configuration reached after the single transition. -/
def acceptedCfg (x : Input) : LocatedCfg State :=
  ⟨⟨State.accept, (initial (Q := State) x).core.Tape.write Symbol.blank⟩, 0⟩

/-- The first machine transition is the advertised accepting write. -/
theorem step_initial (x : Input) :
    machine.step (initial x) = some (acceptedCfg x) := by
  simp [Machine.step, machine, transition, initial, acceptedCfg,
    Turing.TM0.init]

/-- `runFor` reaches the accepting configuration at time one. -/
theorem run_one (x : Input) : machine.runFor x 1 = acceptedCfg x := by
  simp [Machine.runFor, step_initial]

/-- The machine is halted by time one. -/
theorem halted_one (x : Input) : machine.HaltedBy x 1 := by
  unfold Machine.HaltedBy
  rw [run_one]
  simp [Machine.step, machine, transition, acceptedCfg]

/-- Every binary input is accepted. -/
theorem accepts_all (x : Input) : machine.Accepts x := by
  refine ⟨1, halted_one x, ?_⟩
  rw [run_one]
  simp [acceptedCfg, machine]

/-- During times zero and one the head remains at the origin. -/
theorem run_head (x : Input) (j : ℕ) (hj : j ≤ 1) :
    (machine.runFor x j).head = 0 := by
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · rfl
  · rw [run_one]
    rfl

/-- The interval `[0,|x|]` contains the head history and every input cell. -/
theorem uses_space (x : Input) :
    machine.UsesSpaceThrough x 1 (printedSpace x.length) := by
  refine ⟨0, (x.length : ℤ), by omega, ?_, ?_, ?_⟩
  · simp [printedSpace]
  · intro j hj
    rw [run_head x j hj]
    omega
  · intro i hi
    constructor <;> omega

/-- The one-step acceptor satisfies the formal resource premise. -/
theorem bounds :
    machine.HaltsWithinTimeSpace printedTime printedSpace := by
  intro x
  exact ⟨1, le_rfl, halted_one x, uses_space x⟩

end FastAccept

namespace TwoTile

/-- The paper’s `A` seed tile and `H` answer tile. -/
inductive Role
  | anchor
  | answer
  deriving DecidableEq

instance : Fintype Role :=
  ⟨{Role.anchor, Role.answer}, by intro r; cases r <;> simp⟩

/-- The only two permitted occurrence sites. -/
def site : Role → Position 2
  | .anchor => ![0, 0]
  | .answer => ![1, 0]

/-- `A` has one east glue and `H` the matching west glue. -/
def tile : Role → _root_.MW17.TTy Unit
  | .anchor => _root_.MW17.mkTile none (some ()) none none
  | .answer => _root_.MW17.mkTile none none none (some ())

theorem site_injective : Function.Injective site := by decide

theorem tile_injective : Function.Injective tile := by decide

/-- The fixed two-tile, temperature-one system. -/
noncomputable def system : System 2 Unit := by
  classical
  exact {
    glue := ⟨fun _ => 1⟩
    tileSet := Finset.univ.image tile
    seed := System.SingletonRoot.raw (site .anchor) (tile .anchor)
    temperature := 1
    temperature_pos := Nat.one_pos
    seed_finite := by
      rw [System.SingletonRoot.raw_support]
      exact Set.finite_singleton _
    seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
    seed_usesOnly := by
      intro p candidate hp
      by_cases hroot : p = site .anchor
      · subst p
        rw [System.SingletonRoot.raw_root] at hp
        cases hp
        exact Finset.mem_image.mpr
          ⟨Role.anchor, Finset.mem_univ _, rfl⟩
      · rw [System.SingletonRoot.raw_of_ne (tile .anchor) hroot] at hp
        cases hp
    seed_stable := stable_one_of_bindingConnected
      (System.SingletonRoot.raw_bindingConnected _
        (site .anchor) (tile .anchor)) }

/-- The system operates at temperature one. -/
theorem temperature_one : system.TemperatureOne := rfl

/-- Unfolding lemma for the singleton seed. -/
theorem system_seed :
    system.seed = System.SingletonRoot.raw (site .anchor) (tile .anchor) := rfl

/-- Every named tile belongs to the fixed inventory. -/
theorem tile_mem (role : Role) : tile role ∈ system.tileSet := by
  classical
  change tile role ∈ Finset.univ.image tile
  exact Finset.mem_image.mpr ⟨role, Finset.mem_univ _, rfl⟩

/-- Inventory membership names one of the two roles. -/
theorem mem_tileSet_iff (candidate : _root_.MW17.TTy Unit) :
    candidate ∈ system.tileSet ↔ ∃ role, candidate = tile role := by
  classical
  change candidate ∈ Finset.univ.image tile ↔ _
  constructor
  · intro h
    obtain ⟨role, -, hrole⟩ := Finset.mem_image.mp h
    exact ⟨role, hrole.symm⟩
  · rintro ⟨role, rfl⟩
    exact tile_mem role

/-- The anchor occurs in the initial state. -/
@[simp]
theorem seed_root :
    system.seedState.1 (site .anchor) = some (tile .anchor) := by
  change system.seed (site .anchor) = some (tile .anchor)
  rw [system_seed, System.SingletonRoot.raw_root]

/-- A positive inventory bond fixes the unique intended relative sites. -/
theorem bond_site :
    ∀ (child neighbour : Role) (direction : Direction 2),
      0 < bondStrength system.glue.interactionLaw
        (tile child) (tile neighbour) direction →
      Position.translate direction.step (site child) = site neighbour := by
  decide

/-- Pointwise occurrence discipline for the two-tile system. -/
def AtSite (p : Position 2) (candidate : _root_.MW17.TTy Unit) : Prop :=
  ∃ role, p = site role ∧ candidate = tile role

/-- The singleton seed satisfies the occurrence discipline. -/
theorem seed_pointwise :
    System.PointwiseHolds system AtSite system.seedState := by
  intro p candidate hp
  change system.seed p = some candidate at hp
  rw [system_seed] at hp
  by_cases hroot : p = site .anchor
  · subst p
    rw [System.SingletonRoot.raw_root] at hp
    exact ⟨Role.anchor, rfl, (Option.some.inj hp).symm⟩
  · rw [System.SingletonRoot.raw_of_ne (tile .anchor) hroot] at hp
    cases hp

/-- One legal attachment preserves the occurrence discipline. -/
theorem pointwise_step
    (before : system.State) (p : Position 2)
    (candidate : _root_.MW17.TTy Unit)
    (hbefore : System.PointwiseHolds system AtSite before)
    (hattach : system.CanAttach before p candidate) :
    AtSite p candidate := by
  obtain ⟨role, hcandidate⟩ :=
    (mem_tileSet_iff candidate).mp hattach.1
  subst candidate
  obtain ⟨direction, neighbour, hneighbour, hpositive⟩ :=
    System.exists_supporting_neighbour system hattach
  obtain ⟨other, hsite, htile⟩ := hbefore _ _ hneighbour
  subst neighbour
  have hp : p = site role :=
    Position.translate_injective direction.step
      (hsite.trans (bond_site role other direction hpositive).symm)
  exact ⟨role, hp, rfl⟩

/-- Every finite or omega producible state contains only the two intended
occurrences. -/
theorem occurrence_of_producible {a : system.State}
    (ha : system.Producible a) :
    System.PointwiseHolds system AtSite a :=
  System.pointwise_of_producible system seed_pointwise pointwise_step ha

/-- If the answer site is vacant while the anchor remains, `H` can attach. -/
theorem answer_can_attach (a : system.State)
    (hroot : a.1 (site .anchor) = some (tile .anchor))
    (hfree : a.1 (site .answer) = none) :
    system.CanAttach a (site .answer) (tile .answer) := by
  apply System.CanAttach.of_positiveRouteStep system temperature_one a
    (parent := (site .anchor, tile .anchor))
    (child := (site .answer, tile .answer))
  · exact hroot
  · exact tile_mem .answer
  · exact hfree
  · exact ⟨_root_.MW17.west, by decide, by decide⟩

/-- Every terminal producible state contains `H` at `(1,0)`. -/
theorem terminal_answer (a : system.State)
    (ha : system.Producible a) (hterminal : system.Terminal a) :
    a.1 (site .answer) = some (tile .answer) := by
  have hroot : a.1 (site .anchor) = some (tile .anchor) :=
    (System.Produces.isSubconfiguration system ha)
      (site .anchor) (tile .anchor) seed_root
  cases hanswer : a.1 (site .answer) with
  | none =>
      have hattach := answer_can_attach a hroot hanswer
      exact ((system.terminal_iff_no_canAttach a).mp hterminal
        (site .answer) (tile .answer) hattach).elim
  | some candidate =>
      obtain ⟨role, hsite, htile⟩ :=
        occurrence_of_producible ha (site .answer) candidate hanswer
      have hrole : Role.answer = role := site_injective hsite
      subst role
      simp [htile]

/-- In every producible state containing `H`, that occurrence is globally
rightmost. -/
theorem answer_rightmost {a : system.State}
    (ha : system.Producible a)
    (hanswer : a.1 (site .answer) = some (tile .answer)) :
    _root_.MW17.HasAnswerOnRightmostColumn a.1 (tile .answer) := by
  refine ⟨⟨site .answer, hanswer⟩, ?_⟩
  intro p hp q hq
  obtain ⟨answerRole, hpSite, hpTile⟩ :=
    occurrence_of_producible ha p (tile .answer) hp
  have hanswerRole : answerRole = Role.answer :=
    tile_injective hpTile.symm
  subst answerRole
  obtain ⟨qTile, hqTile⟩ := Option.ne_none_iff_exists'.mp hq
  obtain ⟨qRole, hqSite, -⟩ :=
    occurrence_of_producible ha q qTile hqTile
  rw [hpSite, hqSite]
  cases qRole <;> decide

/-- The selected box is at least two cells wide and high. -/
theorem two_le_box (n : ℕ) : 2 ≤ printedBox n := by
  unfold printedBox
  exact Nat.le_max_left _ _

/-- The selected box dominates the formal input-space bound. -/
theorem space_le_box (n : ℕ) : printedSpace n ≤ printedBox n := by
  unfold printedBox
  exact Nat.le_max_right _ _

/-- The singleton seed lies in the required `B×B` square. -/
theorem seed_in_rectangle (n : ℕ) :
    system.seed.support ⊆
      _root_.MW17.rectangle (printedBox n) (printedBox n) := by
  rw [system_seed, System.SingletonRoot.raw_support]
  intro p hp
  simp only [Set.mem_singleton_iff] at hp
  subst p
  have hbox : (2 : ℤ) ≤ (printedBox n : ℤ) := by
    exact_mod_cast two_le_box n
  simp only [_root_.MW17.rectangle, Set.mem_setOf_eq]
  simp [site]
  omega

/-- Every producible support lies in the literal `tB×B` rectangle. -/
theorem support_in_rectangle {a : system.State}
    (ha : system.Producible a) (n : ℕ) :
    a.1.support ⊆
      _root_.MW17.rectangle
        (printedTime n * printedBox n) (printedBox n) := by
  intro p hp
  obtain ⟨candidate, hcandidate⟩ := Option.ne_none_iff_exists'.mp hp
  obtain ⟨role, hsite, -⟩ :=
    occurrence_of_producible ha p candidate hcandidate
  rw [hsite]
  have hbox : (2 : ℤ) ≤ (printedBox n : ℤ) := by
    exact_mod_cast two_le_box n
  simp only [_root_.MW17.rectangle, Set.mem_setOf_eq]
  cases role <;> simp [site, printedTime] <;> omega

/-- The answer tile witnesses nonemptiness of the literal final slab. -/
theorem final_window_hit {a : system.State}
    (hanswer : a.1 (site .answer) = some (tile .answer)) (n : ℕ) :
    (a.1.support ∩
      _root_.MW17.finalWindow printedTime printedBox n).Nonempty := by
  refine ⟨site .answer, ?_⟩
  constructor
  · show a.1 (site .answer) ≠ none
    rw [hanswer]
    simp
  · have hbox : (2 : ℤ) ≤ (printedBox n : ℤ) := by
      exact_mod_cast two_le_box n
    simp [_root_.MW17.finalWindow, printedTime, site]
    omega

/-- The input-independent fixed simulator family. -/
noncomputable def family : _root_.MW17.SimulatorFamily Unit where
  glue := system.glue
  tileSet := system.tileSet
  system := fun _ => system
  same_glue := fun _ => rfl
  same_tileSet := fun _ => rfl
  temperatureOne := fun _ => temperature_one

/-- The two-tile family satisfies the exact landed `BoundedSimulation`
predicate. -/
theorem bounded_simulation :
    _root_.MW17.BoundedSimulation FastAccept.machine
      printedTime printedSpace printedBox family (tile .answer) := by
  refine ⟨space_le_box, ?_, ?_⟩
  · change tile Role.answer ∈ system.tileSet
    exact tile_mem .answer
  · intro x
    change system.seed.support ⊆
        _root_.MW17.rectangle
          (printedBox x.length) (printedBox x.length) ∧
      ∀ a : system.State,
        system.Producible a → system.Terminal a →
          a.1.support ⊆
              _root_.MW17.rectangle
                (printedTime x.length * printedBox x.length)
                (printedBox x.length) ∧
            (a.1.support ∩
              _root_.MW17.finalWindow
                printedTime printedBox x.length).Nonempty ∧
            (_root_.MW17.HasAnswerOnRightmostColumn
              a.1 (tile .answer) ↔ FastAccept.machine.Accepts x)
    refine ⟨seed_in_rectangle x.length, ?_⟩
    intro a ha hterminal
    have hanswer := terminal_answer a ha hterminal
    refine ⟨support_in_rectangle ha x.length,
      final_window_hit hanswer x.length, ?_⟩
    constructor
    · intro _
      exact FastAccept.accepts_all x
    · intro _
      exact answer_rightmost ha hanswer

end TwoTile

/-- **Literal printed Theorem 1.2 is false.**  There is a total machine with
constant prescribed time one, a valid space bound, and a fixed two-tile
temperature-one family satisfying every field of `BoundedSimulation`. -/
theorem printed_thm_1_2_false_proof :
    ∃ (M : _root_.MW17.BoundedTM.Machine FastAccept.State)
      (t s B : ℕ → ℕ)
      (F : _root_.MW17.SimulatorFamily Unit)
      (H : _root_.MW17.TTy Unit),
      M.HaltsWithinTimeSpace t s ∧
      (∀ n, t n = 1) ∧
      (∀ x : _root_.MW17.BoundedTM.Input, M.Accepts x) ∧
      _root_.MW17.BoundedSimulation M t s B F H := by
  refine ⟨FastAccept.machine, printedTime, printedSpace, printedBox,
    TwoTile.family, TwoTile.tile TwoTile.Role.answer,
    FastAccept.bounds, ?_, FastAccept.accepts_all,
    TwoTile.bounded_simulation⟩
  intro n
  rfl

end Tile.MW17.ErrataProofSteps

end

section
open Tile Tile.MW17 Tile.MW17.ErrataProofSteps Geometry ATAM in
theorem solution :
    ∃ (M : _root_.MW17.BoundedTM.Machine FastAccept.State)
      (t s B : ℕ → ℕ)
      (F : _root_.MW17.SimulatorFamily Unit)
      (H : _root_.MW17.TTy Unit),
      M.HaltsWithinTimeSpace t s ∧
      (∀ n, t n = 1) ∧
      (∀ x : _root_.MW17.BoundedTM.Input, M.Accepts x) ∧
      _root_.MW17.BoundedSimulation M t s B F H :=
  @Tile.MW17.ErrataProofSteps.printed_thm_1_2_false_proof
end
