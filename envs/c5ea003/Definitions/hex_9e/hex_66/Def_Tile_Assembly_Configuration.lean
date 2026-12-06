-- Prove2me | Definitions.hex_9e.hex_66.Def_Tile_Assembly_Configuration
-- name    : Tile_Assembly_Configuration
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-13T02:01:15.54968+00:00
-- url     : https://prove2.me/theorems/9e668264-77cb-4e26-b080-3b2f0ee8119f
-- title:
--   Generic partial configurations
-- statement:
--   # Generic partial configurations
--
--   Assemblies in Meunier et al., Section 2.2 (paper pp. 8--9), are partial maps
--   from lattice positions to tile types.  The partial-map laws do not depend on
--   that particular lattice or on tiles, so this module is parameterized by an
--   arbitrary location type and payload type.  Concrete tile models reuse it by
--   choosing those two carriers.
--
--   **Formalization Note** Verbatim module `Tile.Assembly.Configuration` of the tile formalization (repository commit `e107be34`, branch codex-c7-integration), ported to the platform environment; project imports point at the sibling definition bundles.
-- source:
--   https://github.com/xiangyazi24/tile/blob/e107be345cc7fb3ed5d6e9d5399b0d9553ec907a/Tile/Assembly/Configuration.lean

import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert

/-!
# Generic partial configurations

Assemblies in Meunier et al., Section 2.2 (paper pp. 8--9), are partial maps
from lattice positions to tile types.  The partial-map laws do not depend on
that particular lattice or on tiles, so this module is parameterized by an
arbitrary location type and payload type.  Concrete tile models reuse it by
choosing those two carriers.
-/

namespace Tile

/-- A single-valued partial placement of payloads at locations. -/
abbrev Configuration (ι : Type*) (α : Type*) := ι → Option α

namespace Configuration

/-- The empty partial configuration. -/
def empty {ι α : Type*} : Configuration ι α := fun _ => none

/-- The set of occupied locations. -/
def support {ι α : Type*} (c : Configuration ι α) : Set ι :=
  {p | c p ≠ none}

/-- A location has a specified payload. -/
def HasValue {ι α : Type*} (c : Configuration ι α) (p : ι) (a : α) : Prop :=
  c p = some a

/-- A location is vacant. -/
def Vacant {ι α : Type*} (c : Configuration ι α) (p : ι) : Prop :=
  c p = none

/-- Every value of the smaller configuration is preserved by the larger one. -/
def IsSubconfiguration {ι α : Type*}
    (small large : Configuration ι α) : Prop :=
  ∀ p a, small p = some a → large p = some a

/-- Two partial configurations agree wherever both are defined. -/
def Compatible {ι α : Type*} (a b : Configuration ι α) : Prop :=
  ∀ p x y, a p = some x → b p = some y → x = y

/-- The compatible join uses the left value when it exists. Compatibility
proves that this choice cannot discard a distinct right value. -/
def join {ι α : Type*} (a b : Configuration ι α) (_h : Compatible a b) :
    Configuration ι α := fun p =>
  match a p with
  | some x => some x
  | none => b p

/-- Overlay a finite approximation of `base` with a later configuration:
cells belonging to `base` are revealed only through `approx`, while cells
outside `base` are taken from `later`.  This is the raw dovetail operation for
two omega assembly streams. -/
def baseOverlay {ι α : Type*}
    (base approx later : Configuration ι α) : Configuration ι α :=
  fun p => match base p with
  | some _ => approx p
  | none => later p

/-- Place one payload at a designated location, leaving every other location
unchanged. Freshness is a separate premise of growth theorems. -/
def place {ι α : Type*} [DecidableEq ι] (c : Configuration ι α)
    (p : ι) (x : α) : Configuration ι α :=
  fun q => if q = p then some x else c q

@[simp]
theorem empty_apply {ι α : Type*} (p : ι) :
    (empty : Configuration ι α) p = none := rfl

@[simp]
theorem mem_support {ι α : Type*} (c : Configuration ι α) (p : ι) :
    p ∈ c.support ↔ c p ≠ none := Iff.rfl

/-- Single-valued occupancy is the primitive fact behind the visual rule that
two different tile claims cannot occupy one cell. -/
theorem value_unique {ι α : Type*} {c : Configuration ι α} {p : ι} {x y : α}
    (hx : c p = some x) (hy : c p = some y) : x = y := by
  exact Option.some.inj (hx.symm.trans hy)

theorem isSubconfiguration_refl {ι α : Type*} (c : Configuration ι α) :
    IsSubconfiguration c c := by
  intro p x hx
  exact hx

theorem IsSubconfiguration.trans {ι α : Type*}
    {a b c : Configuration ι α}
    (hab : IsSubconfiguration a b) (hbc : IsSubconfiguration b c) :
    IsSubconfiguration a c := by
  intro p x hx
  exact hbc p x (hab p x hx)

/-- Pointwise extension is antisymmetric. -/
theorem IsSubconfiguration.antisymm {ι α : Type*}
    {a b : Configuration ι α}
    (hab : IsSubconfiguration a b) (hba : IsSubconfiguration b a) :
    a = b := by
  funext p
  cases ha : a p with
  | none =>
      cases hb : b p with
      | none => rfl
      | some value =>
          have := hba p value hb
          rw [ha] at this
          contradiction
  | some value =>
      exact (hab p value ha).symm

/-- Pointwise extension can only enlarge occupied support. -/
theorem IsSubconfiguration.support_mono {ι α : Type*}
    {a b : Configuration ι α} (h : IsSubconfiguration a b) :
    a.support ⊆ b.support := by
  intro p hp
  cases hap : a p with
  | none => exact (hp hap).elim
  | some value =>
      have hbp : b p = some value := h p value hap
      simp [support, hbp]

theorem compatible_refl {ι α : Type*} (c : Configuration ι α) :
    Compatible c c := by
  intro p x y hx hy
  exact value_unique hx hy

theorem Compatible.symm {ι α : Type*} {a b : Configuration ι α}
    (h : Compatible a b) : Compatible b a := by
  intro p x y hx hy
  exact (h p y x hy hx).symm

theorem join_left {ι α : Type*} {a b : Configuration ι α}
    (h : Compatible a b) : IsSubconfiguration a (join a b h) := by
  intro p x hx
  simp [join, hx]

theorem join_right {ι α : Type*} {a b : Configuration ι α}
    (h : Compatible a b) : IsSubconfiguration b (join a b h) := by
  intro p y hy
  unfold join
  cases hx : a p with
  | none => simpa [hx] using hy
  | some x =>
      have hxy : x = y := h p x y hx hy
      simp [hxy]

@[simp]
theorem baseOverlay_of_base_some {ι α : Type*}
    (base approx later : Configuration ι α) {p : ι} {value : α}
    (hbase : base p = some value) :
    baseOverlay base approx later p = approx p := by
  simp [baseOverlay, hbase]

@[simp]
theorem baseOverlay_of_base_none {ι α : Type*}
    (base approx later : Configuration ι α) {p : ι}
    (hbase : base p = none) :
    baseOverlay base approx later p = later p := by
  simp [baseOverlay, hbase]

/-- A base approximation is contained in its overlay. -/
theorem isSubconfiguration_baseOverlay {ι α : Type*}
    {base approx later : Configuration ι α}
    (happrox : IsSubconfiguration approx base) :
    IsSubconfiguration approx (baseOverlay base approx later) := by
  intro p value hvalue
  have hbase := happrox p value hvalue
  simp [baseOverlay, hbase, hvalue]

/-- An overlay is contained in the later configuration whenever
`approx <= base <= later`. -/
theorem baseOverlay_isSubconfiguration {ι α : Type*}
    {base approx later : Configuration ι α}
    (happrox : IsSubconfiguration approx base)
    (hlater : IsSubconfiguration base later) :
    IsSubconfiguration (baseOverlay base approx later) later := by
  intro p value hoverlay
  cases hbase : base p with
  | none => simpa [baseOverlay, hbase] using hoverlay
  | some baseValue =>
      have happroxValue : approx p = some value := by
        simpa [baseOverlay, hbase] using hoverlay
      have hbaseValue := happrox p value happroxValue
      exact hlater p value hbaseValue

/-- If the later configuration is exactly the base, the overlay reduces to
the approximation. -/
theorem baseOverlay_self_right {ι α : Type*}
    {base approx : Configuration ι α}
    (happrox : IsSubconfiguration approx base) :
    baseOverlay base approx base = approx := by
  funext p
  cases hbase : base p with
  | none =>
      cases happroxValue : approx p with
      | none => simp [baseOverlay, hbase]
      | some value =>
          have := happrox p value happroxValue
          rw [hbase] at this
          contradiction
  | some value => simp [baseOverlay, hbase]

/-- Revealing one cell that belongs to the base commutes with overlay. -/
theorem baseOverlay_place_approx {ι α : Type*} [DecidableEq ι]
    (base approx later : Configuration ι α) {p : ι} (value : α)
    (hbase : base p ≠ none) :
    baseOverlay base (approx.place p value) later =
      (baseOverlay base approx later).place p value := by
  funext q
  by_cases hqp : q = p
  · subst q
    cases hbaseValue : base p with
    | none => exact (hbase hbaseValue).elim
    | some baseValue =>
        rw [baseOverlay_of_base_some _ _ _ hbaseValue]
        simp [place]
  · cases hbaseQ : base q <;>
      simp [baseOverlay, hbaseQ, Configuration.place, hqp]

/-- Adding one cell outside the base commutes with overlay. -/
theorem baseOverlay_place_later {ι α : Type*} [DecidableEq ι]
    (base approx later : Configuration ι α) {p : ι} (value : α)
    (hbase : base p = none) :
    baseOverlay base approx (later.place p value) =
      (baseOverlay base approx later).place p value := by
  funext q
  by_cases hqp : q = p
  · subst q
    rw [baseOverlay_of_base_none _ _ _ hbase]
    simp [place]
  · cases hbaseQ : base q <;>
      simp [baseOverlay, hbaseQ, Configuration.place, hqp]

/-- A compatible join is the least common extension in the pointwise order. -/
theorem join_least {ι α : Type*} {a b c : Configuration ι α}
    (h : Compatible a b) (ha : IsSubconfiguration a c)
    (hb : IsSubconfiguration b c) :
    IsSubconfiguration (join a b h) c := by
  intro p x hx
  unfold join at hx
  cases hap : a p with
  | none => exact hb p x (by simpa [hap] using hx)
  | some y =>
      have hyx : y = x := Option.some.inj (by simpa [hap] using hx)
      subst x
      exact ha p y hap

/-- Compatibility is equivalent to existence of a common extension. This is
the reusable theorem replacing diagrammatic collision arguments. -/
theorem compatible_iff_exists_commonExtension {ι α : Type*}
    (a b : Configuration ι α) :
    Compatible a b ↔
      ∃ c, IsSubconfiguration a c ∧ IsSubconfiguration b c := by
  constructor
  · intro h
    exact ⟨join a b h, join_left h, join_right h⟩
  · rintro ⟨c, ha, hb⟩
    intro p x y hx hy
    exact value_unique (ha p x hx) (hb p y hy)

/-- Distinct values claimed at one location forbid a common extension. -/
theorem not_compatible_of_overlap_ne {ι α : Type*}
    {a b : Configuration ι α} {p : ι} {x y : α}
    (hx : a p = some x) (hy : b p = some y) (hne : x ≠ y) :
    ¬Compatible a b := by
  intro h
  exact hne (h p x y hx hy)

@[simp]
theorem place_same {ι α : Type*} [DecidableEq ι]
    (c : Configuration ι α) (p : ι) (x : α) :
    c.place p x p = some x := by
  simp [place]

theorem place_of_ne {ι α : Type*} [DecidableEq ι]
    (c : Configuration ι α) {p q : ι} (x : α) (h : q ≠ p) :
    c.place p x q = c q := by
  simp [place, h]

/-- Placements at distinct cells commute exactly. -/
theorem place_comm_of_ne {ι α : Type*} [DecidableEq ι]
    (c : Configuration ι α) {p q : ι} (x y : α) (hpq : p ≠ q) :
    (c.place p x).place q y = (c.place q y).place p x := by
  funext r
  by_cases hrp : r = p
  · subst r
    simp [place, hpq]
  · by_cases hrq : r = q
    · subst r
      simp [place, hrp]
    · simp [place, hrp, hrq]

/-- A fresh placement preserves every old value. -/
theorem isSubconfiguration_place {ι α : Type*} [DecidableEq ι]
    {c : Configuration ι α} {p : ι} {x : α} (hfree : Vacant c p) :
    IsSubconfiguration c (c.place p x) := by
  intro q y hy
  by_cases hqp : q = p
  · subst q
    rw [hfree] at hy
    contradiction
  · simpa [place, hqp] using hy

/-- Placing the same payload at the same location preserves an existing
subconfiguration relation. -/
theorem IsSubconfiguration.place {ι α : Type*} [DecidableEq ι]
    {small large : Configuration ι α} (h : IsSubconfiguration small large)
    (p : ι) (value : α) :
    IsSubconfiguration (small.place p value) (large.place p value) := by
  intro q candidate hcandidate
  by_cases hqp : q = p
  · subst q
    simpa using hcandidate
  · rw [place_of_ne large value hqp]
    apply h q candidate
    rw [place_of_ne small value hqp] at hcandidate
    exact hcandidate

/-- If a common upper configuration already has the advertised value, then it
also contains the corresponding placement over any smaller configuration. -/
theorem place_le_of_le_of_value {ι α : Type*} [DecidableEq ι]
    {small large : Configuration ι α}
    (h : IsSubconfiguration small large) (p : ι) (value : α)
    (hp : large p = some value) :
    IsSubconfiguration (small.place p value) large := by
  intro q candidate hcandidate
  by_cases hqp : q = p
  · subst q
    have heq : value = candidate := by
      exact Option.some.inj ((place_same small p value).symm.trans hcandidate)
    simpa [heq] using hp
  · apply h q candidate
    simpa [place, hqp] using hcandidate

/-- Placing at one location adds exactly that support point. -/
theorem support_place {ι α : Type*} [DecidableEq ι]
    (c : Configuration ι α) (p : ι) (x : α) :
    (c.place p x).support = insert p c.support := by
  ext q
  by_cases hqp : q = p
  · subst q
    simp [support, place]
  · simp [support, place, hqp]

/-! ## Staged placements

A construction that grows by placing one payload at a time is written as a
chain, `place (place (place c p₁ x₁) p₂ x₂) p₃ x₃`, and the fact one always
needs about it is that it leaves everything off its footprint alone.  Stated on
the chain, that fact carries one disequality hypothesis per stage, so a protocol
with `n` stages needs an `n`-hypothesis lemma and `n` witnesses at every call
site — quadratic in the length of the construction, which is the wrong shape for
something that only ever says "these cells were not touched".

Reifying the chain as a list fixes the shape: one hypothesis, one membership.
The list keeps execution order and permits repeated writes to the same cell, so
nothing about `place` is lost; and it needs no decidable equality beyond the one
`place` already requires. -/

/-- **One staged placement**: a payload and the location it goes to. -/
structure Placement (ι α : Type*) where
  /-- Where the payload goes. -/
  pos : ι
  /-- What is placed there. -/
  payload : α

/-- **Run a list of placements in order**, each on the result of the last.  A
later placement at an already-occupied location overwrites it, exactly as
`place` does. -/
def runPlacements {ι α : Type*} [DecidableEq ι] (c : Configuration ι α) :
    List (Placement ι α) → Configuration ι α
  | [] => c
  | s :: rest => runPlacements (c.place s.pos s.payload) rest

@[simp]
theorem runPlacements_nil {ι α : Type*} [DecidableEq ι] (c : Configuration ι α) :
    runPlacements c [] = c := rfl

@[simp]
theorem runPlacements_cons {ι α : Type*} [DecidableEq ι] (c : Configuration ι α)
    (s : Placement ι α) (rest : List (Placement ι α)) :
    runPlacements c (s :: rest) = runPlacements (c.place s.pos s.payload) rest :=
  rfl

/-- **Off its footprint, a staged run changes nothing.**

This is the whole point of the reification: one hypothesis instead of one per
stage.  The induction generalizes the configuration, because after consuming the
head the hypothesis must apply to the *updated* configuration — the run executes
left to right while the `place_of_ne` peel goes right to left, and generalizing
is what reconciles them. -/
theorem runPlacements_of_not_mem {ι α : Type*} [DecidableEq ι]
    {c : Configuration ι α} {l : List (Placement ι α)} {q : ι}
    (h : q ∉ l.map Placement.pos) : runPlacements c l q = c q := by
  induction l generalizing c with
  | nil => rfl
  | cons s rest ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at h
      calc runPlacements c (s :: rest) q
          = runPlacements (c.place s.pos s.payload) rest q := rfl
        _ = (c.place s.pos s.payload) q := ih h.2
        _ = c q := Configuration.place_of_ne c s.payload h.1

/-- **And on its footprint, a cell keeps what was placed there** — provided no
later stage writes to it again, which is the case every staged construction is
actually in.  Together with `runPlacements_of_not_mem` this settles both
questions one asks of a run: what it left alone, and what it put down. -/
theorem place_runPlacements_of_not_mem {ι α : Type*} [DecidableEq ι]
    {c : Configuration ι α} {l : List (Placement ι α)} {q : ι} {x : α}
    (h : q ∉ l.map Placement.pos) :
    runPlacements (c.place q x) l q = some x := by
  rw [runPlacements_of_not_mem h]
  simp [place]

/-- Running a concatenation is running one run after the other, which is what
lets a construction be assembled from named segments without flattening them. -/
theorem runPlacements_append {ι α : Type*} [DecidableEq ι]
    (c : Configuration ι α) (l m : List (Placement ι α)) :
    runPlacements c (l ++ m) = runPlacements (runPlacements c l) m := by
  induction l generalizing c with
  | nil => rfl
  | cons s rest ih => simpa using ih (c.place s.pos s.payload)

end Configuration
end Tile


