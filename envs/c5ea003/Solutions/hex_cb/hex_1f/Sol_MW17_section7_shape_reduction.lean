-- Prove2me | solution 1 for MW17.section7_shape_reduction
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-21T22:57:23.340143+00:00
-- url     : https://prove2.me/submissions/20fddbb4-5ea2-46c4-8135-302bcbfb362f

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

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

theorem glue_eq_of_lt {a b : ℕ} (ha : a < N + 2) (hb : b < N + 2)
    (h : glue.{u} N a = glue.{u} N b) : a = b := by
  have h' := congrArg (fun x => x.down.val) h
  simp only [glue, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  exact h'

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

/- Lemmas.Sec7A -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

namespace Sec7

set_option linter.unusedSectionVars false

variable {Label : Type v} [DecidableEq Label]

theorem west_ne_east : west ≠ east := by
  intro h
  have := congrArg Direction.sign h
  simp [west, east] at this

theorem north_ne_east : north ≠ east := by
  intro h
  have := congrArg Direction.axis h
  simp [north, east] at this

theorem south_ne_east : south ≠ east := by
  intro h
  have := congrArg Direction.axis h
  simp [south, east] at this

theorem retag_east_self (H : TTy Label) :
    retagTile H H east = some (Sum.inr 0) := by
  simp [retagTile]

theorem retag_east_of_ne {H σ : TTy Label} (h : σ ≠ H) :
    retagTile H σ east = (σ east).map Sum.inl := by
  simp [retagTile, h]

theorem retag_west (H σ : TTy Label) :
    retagTile H σ west = (σ west).map Sum.inl := by
  simp [retagTile, west_ne_east]

theorem retag_north (H σ : TTy Label) :
    retagTile H σ north = (σ north).map Sum.inl := by
  simp [retagTile, north_ne_east]

theorem retag_south (H σ : TTy Label) :
    retagTile H σ south = (σ south).map Sum.inl := by
  simp [retagTile, south_ne_east]

theorem retag_east_cases (H σ : TTy Label) :
    (σ = H ∧ retagTile H σ east = some (Sum.inr 0)) ∨
      (σ ≠ H ∧ retagTile H σ east = (σ east).map Sum.inl) := by
  by_cases h : σ = H
  · subst h
    exact Or.inl ⟨rfl, retag_east_self _⟩
  · exact Or.inr ⟨h, retag_east_of_ne h⟩

/-- `retagTile` is injective. -/
theorem retag_injective (H : TTy Label) : Function.Injective (retagTile H) := by
  intro σ σ' h
  by_cases h1 : σ = H
  · by_cases h2 : σ' = H
    · rw [h1, h2]
    · exfalso
      have := congrFun h east
      rw [h1, retag_east_self, retag_east_of_ne h2] at this
      cases hh : σ' east with
      | none => simp [hh] at this
      | some g => simp [hh] at this
  · by_cases h2 : σ' = H
    · exfalso
      have := congrFun h east
      rw [h2, retag_east_self, retag_east_of_ne h1] at this
      cases hh : σ east with
      | none => simp [hh] at this
      | some g => simp [hh] at this
    · funext d
      rcases dir_cases d with rfl | rfl | rfl | rfl
      · have := congrFun h east
        rw [retag_east_of_ne h1, retag_east_of_ne h2] at this
        cases h3 : σ east <;> cases h4 : σ' east <;> simp_all
      · have := congrFun h west
        rw [retag_west, retag_west] at this
        cases h3 : σ west <;> cases h4 : σ' west <;> simp_all
      · have := congrFun h north
        rw [retag_north, retag_north] at this
        cases h3 : σ north <;> cases h4 : σ' north <;> simp_all
      · have := congrFun h south
        rw [retag_south, retag_south] at this
        cases h3 : σ south <;> cases h4 : σ' south <;> simp_all

theorem rayStart_north : rayStart Label north = some (Sum.inr 1) := rfl

theorem rayStart_east : rayStart Label east = none := rfl

theorem rayStart_south : rayStart Label south = none := rfl

theorem rayStart_west : rayStart Label west = some (Sum.inr 0) := rfl

theorem rayUp_north : rayUp Label north = some (Sum.inr 1) := rfl

theorem rayUp_east : rayUp Label east = none := rfl

theorem rayUp_south : rayUp Label south = some (Sum.inr 1) := rfl

theorem rayUp_west : rayUp Label west = none := rfl

theorem rayStart_ne_rayUp : rayStart Label ≠ rayUp Label := by
  intro h
  have := congrFun h south
  simp [rayStart_south, rayUp_south] at this

theorem rayStart_ne_retag (H σ : TTy Label) : rayStart Label ≠ retagTile H σ := by
  intro h
  have := congrFun h west
  rw [rayStart_west, retag_west] at this
  cases hh : σ west <;> simp [hh] at this

theorem rayUp_ne_retag (H σ : TTy Label) : rayUp Label ≠ retagTile H σ := by
  intro h
  have := congrFun h north
  rw [rayUp_north, retag_north] at this
  cases hh : σ north <;> simp [hh] at this

open Classical in
/-- Partial inverse of `retagTile`: `none` on the two fresh ray tiles. -/
noncomputable def unretag (H : TTy Label) (τ : TTy (Section7Label Label)) :
    Option (TTy Label) :=
  if h : ∃ σ, retagTile H σ = τ then some h.choose else none

theorem unretag_retag (H σ : TTy Label) : unretag H (retagTile H σ) = some σ := by
  have h : ∃ σ', retagTile H σ' = retagTile H σ := ⟨σ, rfl⟩
  rw [unretag, dif_pos h]
  exact congrArg some (retag_injective H h.choose_spec)

theorem unretag_rayStart (H : TTy Label) : unretag H (rayStart Label) = none := by
  rw [unretag, dif_neg]
  rintro ⟨σ, hσ⟩
  exact rayStart_ne_retag H σ hσ.symm

theorem unretag_rayUp (H : TTy Label) : unretag H (rayUp Label) = none := by
  rw [unretag, dif_neg]
  rintro ⟨σ, hσ⟩
  exact rayUp_ne_retag H σ hσ.symm

theorem retag_of_unretag {H : TTy Label} {τ : TTy (Section7Label Label)} {σ : TTy Label}
    (h : unretag H τ = some σ) : retagTile H σ = τ := by
  rw [unretag] at h
  split_ifs at h with hex
  · cases h
    exact hex.choose_spec

/-- Membership in the augmented inventory. -/
theorem mem_inventory_cases {V : Finset (TTy Label)} {τ : TTy (Section7Label Label)}
    {H' : TTy Label} (h : τ ∈ section7Inventory V H') :
    (∃ σ ∈ V, retagTile H' σ = τ) ∨ τ = rayStart Label ∨ τ = rayUp Label := by
  unfold section7Inventory at h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp h
    exact Or.inl ⟨σ, hσ, rfl⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact Or.inr h

theorem retag_mem_inventory {V : Finset (TTy Label)} {H σ : TTy Label} (h : σ ∈ V) :
    retagTile H σ ∈ section7Inventory V H :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)

theorem rayStart_mem_inventory (V : Finset (TTy Label)) (H : TTy Label) :
    rayStart Label ∈ section7Inventory V H := by
  unfold section7Inventory
  simp

theorem rayUp_mem_inventory (V : Finset (TTy Label)) (H : TTy Label) :
    rayUp Label ∈ section7Inventory V H := by
  unfold section7Inventory
  simp

theorem section7_strength_inl (G : GluePhysics Label) (a : Label) :
    (section7Physics G).strength (Sum.inl a) = G.strength a := by
  cases G; rfl

theorem section7_strength_inr (G : GluePhysics Label) (k : Fin 2) :
    (section7Physics G).strength (Sum.inr k) = 1 := by
  cases G; rfl

theorem bond7_map_inl (G : GluePhysics Label) (a b : GluePort Label) :
    (section7Physics G).bond (a.map Sum.inl) (b.map Sum.inl) = G.bond a b := by
  cases a with
  | none => simp
  | some a =>
    cases b with
    | none => simp
    | some b =>
      by_cases h : a = b
      · subst h
        simp [GluePhysics.bond, section7_strength_inl]
      · simp [GluePhysics.bond, h]

theorem bond7_inr_map_inl (G : GluePhysics Label) (k : Fin 2) (b : GluePort Label) :
    (section7Physics G).bond (some (Sum.inr k)) (b.map Sum.inl) = 0 := by
  cases b <;> simp [GluePhysics.bond]

theorem bond7_map_inl_inr (G : GluePhysics Label) (k : Fin 2) (a : GluePort Label) :
    (section7Physics G).bond (a.map Sum.inl) (some (Sum.inr k)) = 0 := by
  cases a <;> simp [GluePhysics.bond]

theorem bond7_inr_self (G : GluePhysics Label) (k : Fin 2) :
    (section7Physics G).bond (some (Sum.inr k)) (some (Sum.inr k)) = 1 := by
  simp [GluePhysics.bond, section7_strength_inr]

/-- `H`'s east glue is inert on the inventory `V`. -/
def Inert (G : GluePhysics Label) (V : Finset (TTy Label)) (H : TTy Label) : Prop :=
  ∀ σ ∈ V, G.bond (H east) (σ west) = 0

/-- On an inert inventory, retagging preserves every bond strength between old tiles. -/
theorem bondStrength_retag {G : GluePhysics Label} {V : Finset (TTy Label)} {H : TTy Label}
    (hin : Inert G V H) {σ σ' : TTy Label} (hσ : σ ∈ V) (hσ' : σ' ∈ V) (e : Direction 2) :
    bondStrength (section7Physics G).interactionLaw (retagTile H σ) (retagTile H σ') e =
      bondStrength G.interactionLaw σ σ' e := by
  unfold bondStrength
  show (section7Physics G).bond _ _ = G.bond _ _
  rcases dir_cases e with rfl | rfl | rfl | rfl
  · simp only [east_opposite, retag_west]
    rcases retag_east_cases H σ with ⟨rfl, h1⟩ | ⟨_, h1⟩
    · rw [h1, bond7_inr_map_inl]
      exact (hin σ' hσ').symm
    · rw [h1, bond7_map_inl]
  · simp only [west_opposite, retag_west]
    rcases retag_east_cases H σ' with ⟨rfl, h1⟩ | ⟨_, h1⟩
    · rw [h1, bond7_map_inl_inr, GluePhysics.bond_symmetric]
      exact (hin σ hσ).symm
    · rw [h1, bond7_map_inl]
  · simp only [north_opposite, retag_north, retag_south, bond7_map_inl]
  · simp only [south_opposite, retag_north, retag_south, bond7_map_inl]

end Sec7

end MW17

end

/- Lemmas.Sec7B -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

namespace Sec7

variable {Label : Type v} [DecidableEq Label]

theorem retagAssembly_apply (H : TTy Label) (a : Raw Label) (p : Pos) :
    retagAssembly H a p = (a p).map (retagTile H) := rfl

theorem mem_retag_support (H : TTy Label) (a : Raw Label) (p : Pos) :
    p ∈ (retagAssembly H a).support ↔ p ∈ a.support := by
  simp only [Configuration.mem_support, retagAssembly_apply]
  cases a p <;> simp

theorem retag_support (H : TTy Label) (a : Raw Label) :
    (retagAssembly H a).support = a.support :=
  Set.ext (mem_retag_support H a)

theorem mem_translate_support {α : Type*} (c : Configuration Pos α) (w p : Pos) :
    p ∈ (c.translate w).support ↔ p - w ∈ c.support := Iff.rfl

theorem translate_apply_add {α : Type*} (c : Configuration Pos α) (w p : Pos) :
    c.translate w (w + p) = c p := by
  have := Configuration.translate_apply w c p
  simpa [Position.translate] using this

theorem translate_finite {α : Type*} {c : Configuration Pos α} (h : c.support.Finite) (w : Pos) :
    (c.translate w).support.Finite := by
  refine (h.image (fun p => w + p)).subset ?_
  intro p hp
  refine ⟨p - w, hp, ?_⟩
  simp

theorem isAssembly_translate {α : Type*} {c : Configuration Pos α} (h : IsAssembly c) (w : Pos) :
    IsAssembly (c.translate w) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp⟩ := h.1
    refine ⟨w + p, ?_⟩
    rw [Configuration.mem_support, translate_apply_add]
    exact hp
  · intro x hx y hy
    have hx0 : x - w ∈ c.support := hx
    have hy0 : y - w ∈ c.support := hy
    have hpath := h.2 hx0 hy0
    have hlift : Relation.ReflTransGen (RestrictedEdge Adjacent (c.translate w).support)
        (w + (x - w)) (w + (y - w)) :=
      Relation.ReflTransGen.lift (fun p => w + p) (fun a b hab => by
        obtain ⟨ha, hb, e, he⟩ := hab
        refine ⟨?_, ?_, e, ?_⟩
        · show w + a - w ∈ c.support
          simpa using ha
        · show w + b - w ∈ c.support
          simpa using hb
        · subst he
          simp only [Position.translate]
          exact add_left_comm w e.step a) hpath
    simpa using hlift

theorem isAssembly_retag {H : TTy Label} {a : Raw Label} (h : IsAssembly a) :
    IsAssembly (retagAssembly H a) := by
  unfold IsAssembly at *
  rw [retag_support]
  exact h

theorem faceStrength_retag {G : GluePhysics Label} {V : Finset (TTy Label)} {H : TTy Label}
    (hin : Inert G V H) {a : Raw Label} (ha : UsesOnly V a) (f : Face 2) :
    faceStrength (section7Physics G).interactionLaw (retagAssembly H a) f =
      faceStrength G.interactionLaw a f := by
  unfold faceStrength
  simp only [retagAssembly_apply]
  cases h1 : a f.cell with
  | none => simp
  | some σ =>
    cases h2 : a f.neighbor with
    | none => simp
    | some σ' =>
      simp only [Option.map_some]
      exact bondStrength_retag hin (ha _ _ h1) (ha _ _ h2) _

theorem bindingConnected_retag_translate {G : GluePhysics Label} {V : Finset (TTy Label)}
    {H : TTy Label} (hin : Inert G V H) {a : Raw Label} (ha : UsesOnly V a)
    (hbc : BindingConnected G.interactionLaw a) (w : Pos) :
    BindingConnected (section7Physics G).interactionLaw ((retagAssembly H a).translate w) := by
  intro x hx y hy
  have hx0 : x - w ∈ a.support := by
    have : x - w ∈ (retagAssembly H a).support := hx
    rwa [retag_support] at this
  have hy0 : y - w ∈ a.support := by
    have : y - w ∈ (retagAssembly H a).support := hy
    rwa [retag_support] at this
  have hpath := hbc hx0 hy0
  have hlift : Relation.ReflTransGen
      (RestrictedEdge (Bonded (section7Physics G).interactionLaw
        ((retagAssembly H a).translate w)) ((retagAssembly H a).translate w).support)
      (w + (x - w)) (w + (y - w)) :=
    Relation.ReflTransGen.lift (fun p => w + p) (fun p q hpq => by
    obtain ⟨hp, hq, f, hc, hn, hpos⟩ := hpq
    refine ⟨?_, ?_, f.translate w, ?_, ?_, ?_⟩
    · rw [mem_translate_support, retag_support]
      simpa using hp
    · rw [mem_translate_support, retag_support]
      simpa using hq
    · rw [Face.translate_cell, hc]
      rfl
    · rw [Face.translate_neighbor, hn]
      rfl
    · unfold PositiveBond at *
      rw [faceStrength_translate, faceStrength_retag hin ha]
      exact hpos) hpath
  simpa using hlift

/-- The Section 7 system built from a temperature-one system `S` with `H`'s east glue inert. -/
noncomputable def sys7 (S : System 2 Label) (H : TTy Label) (w : Pos)
    (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H) :
    System 2 (Section7Label Label) where
  glue := section7Physics S.glue
  tileSet := section7Inventory S.tileSet H
  seed := (retagAssembly H S.seed).translate w
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by
    apply translate_finite
    rw [retag_support]
    exact S.seed_finite
  seed_isAssembly := isAssembly_translate (isAssembly_retag S.seed_isAssembly) w
  seed_usesOnly := by
    intro p tile hp
    have hp' : (S.seed (p - w)).map (retagTile H) = some tile := hp
    cases h : S.seed (p - w) with
    | none => rw [h] at hp'; simp at hp'
    | some σ =>
      rw [h] at hp'
      simp only [Option.map_some, Option.some.injEq] at hp'
      subst hp'
      exact retag_mem_inventory (S.seed_usesOnly _ _ h)
  seed_stable := by
    apply stable_one_of_bindingConnected
    apply bindingConnected_retag_translate hin S.seed_usesOnly
    apply bindingConnected_of_stable_one
    have := S.seed_stable
    rwa [hT] at this

@[simp] theorem sys7_glue (S : System 2 Label) (H : TTy Label) (w : Pos)
    (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H) :
    (sys7 S H w hT hin).glue = section7Physics S.glue := rfl

@[simp] theorem sys7_tileSet (S : System 2 Label) (H : TTy Label) (w : Pos)
    (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H) :
    (sys7 S H w hT hin).tileSet = section7Inventory S.tileSet H := rfl

@[simp] theorem sys7_seed (S : System 2 Label) (H : TTy Label) (w : Pos)
    (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H) :
    (sys7 S H w hT hin).seed = (retagAssembly H S.seed).translate w := rfl

@[simp] theorem sys7_temperature (S : System 2 Label) (H : TTy Label) (w : Pos)
    (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H) :
    (sys7 S H w hT hin).temperature = 1 := rfl

theorem enabledAt_of_bond {Lb : Type*} (law : Model.InteractionLaw (GluePort Lb))
    (c : RawAssembly 2 (GluePort Lb)) (p : Pos) (τ : TTy Lb) (hvac : c p = none)
    (e : Direction 2) {nb : TTy Lb} (hnb : c (Position.translate e.step p) = some nb)
    (hb : 0 < bondStrength law τ nb e) : EnabledAt 1 law c p τ := by
  refine (enabledAt_one_iff _ _ _ _).mpr ⟨hvac, e, ?_⟩
  unfold SupportingSide contribution
  rw [hnb]
  exact hb

theorem west_translate_east (p : Pos) :
    Position.translate west.step (Position.translate east.step p) = p := by
  apply pos_ext
  · simp [Position.translate]
  · simp [Position.translate]

theorem inert_of_accepted {Q : Type w} [Inhabited Q] [DecidableEq Q]
    {M : BoundedTM.Machine Q} {t s B : ℕ → ℕ}
    {F : SimulatorFamily Label} {H : TTy Label}
    (hsim : BoundedSimulation M t s B F H) (haccepts : ∃ x : BoundedTM.Input, M.Accepts x) :
    Inert F.glue F.tileSet H := by
  obtain ⟨x, hx⟩ := haccepts
  obtain ⟨fin, hprod, hterm⟩ := (F.system x).exists_terminalExtension (F.system x).seedState
  obtain ⟨_, _, hiff⟩ := (hsim.2.2 x).2 fin hprod hterm
  obtain ⟨⟨p, hp⟩, hright⟩ := hiff.mpr hx
  have hright' := hright p hp
  intro σ hσ
  by_contra hne
  have hvac : fin.1 (Position.translate east.step p) = none := by
    by_contra hocc
    have := hright' _ hocc
    simp [Position.translate] at this
  have hb : 0 < bondStrength (F.system x).glue.interactionLaw σ H west := by
    unfold bondStrength
    show 0 < (F.system x).glue.bond (σ west) (H west.opposite)
    rw [F.same_glue, west_opposite, GluePhysics.bond_symmetric]
    exact Nat.pos_of_ne_zero hne
  have hatt : (F.system x).CanAttach fin (Position.translate east.step p) σ := by
    refine ⟨by rw [F.same_tileSet]; exact hσ, ?_⟩
    rw [(F.temperatureOne x)]
    refine enabledAt_of_bond _ _ _ _ hvac west (nb := H) ?_ hb
    rw [west_translate_east]
    exact hp
  exact ((F.system x).terminal_iff_no_canAttach fin).mp hterm _ _ hatt

end Sec7

end MW17

end

/- Lemmas.Sec7C1 -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

namespace Sec7

set_option linter.unusedSectionVars false

variable {Label : Type v} [DecidableEq Label]

theorem bs_def (G : GluePhysics Label) (τ nb : TTy (Section7Label Label)) (e : Direction 2) :
    bondStrength (section7Physics G).interactionLaw τ nb e =
      (section7Physics G).bond (τ e) (nb e.opposite) := rfl

/-- Tiles that can occur in the augmented inventory. -/
def InvTile (H : TTy Label) (nb : TTy (Section7Label Label)) : Prop :=
  (∃ σ, nb = retagTile H σ) ∨ nb = rayStart Label ∨ nb = rayUp Label

theorem invTile_of_mem {V : Finset (TTy Label)} {H : TTy Label}
    {a : Raw (Section7Label Label)} (hU : UsesOnly (section7Inventory V H) a) {p : Pos}
    {nb : TTy (Section7Label Label)} (h : a p = some nb) : InvTile H nb := by
  rcases mem_inventory_cases (hU _ _ h) with ⟨σ, _, hσ⟩ | h | h
  · exact Or.inl ⟨σ, hσ.symm⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem bond_retag_rayUp (G : GluePhysics Label) (H σ : TTy Label) (e : Direction 2) :
    bondStrength (section7Physics G).interactionLaw (retagTile H σ) (rayUp Label) e = 0 := by
  rw [bs_def]
  rcases dir_cases e with rfl | rfl | rfl | rfl
  · simp [rayUp_west]
  · simp [rayUp_east]
  · simp only [north_opposite, rayUp_south, retag_north]
    exact bond7_map_inl_inr G 1 _
  · simp only [south_opposite, rayUp_north, retag_south]
    exact bond7_map_inl_inr G 1 _

theorem bond_retag_rayStart (G : GluePhysics Label) (H σ : TTy Label) (e : Direction 2)
    (h : ¬(σ = H ∧ e = east)) :
    bondStrength (section7Physics G).interactionLaw (retagTile H σ) (rayStart Label) e = 0 := by
  rw [bs_def]
  rcases dir_cases e with rfl | rfl | rfl | rfl
  · simp only [east_opposite, rayStart_west]
    have hσ : σ ≠ H := fun h' => h ⟨h', rfl⟩
    rw [retag_east_of_ne hσ]
    exact bond7_map_inl_inr G 0 _
  · simp [rayStart_east]
  · simp [rayStart_south]
  · simp only [south_opposite, rayStart_north, retag_south]
    exact bond7_map_inl_inr G 1 _

theorem bond_rayStart_east (G : GluePhysics Label) (nb : TTy (Section7Label Label)) :
    bondStrength (section7Physics G).interactionLaw (rayStart Label) nb east = 0 := by
  rw [bs_def]; simp [rayStart_east]

theorem bond_rayStart_south (G : GluePhysics Label) (nb : TTy (Section7Label Label)) :
    bondStrength (section7Physics G).interactionLaw (rayStart Label) nb south = 0 := by
  rw [bs_def]; simp [rayStart_south]

theorem bond_rayUp_east (G : GluePhysics Label) (nb : TTy (Section7Label Label)) :
    bondStrength (section7Physics G).interactionLaw (rayUp Label) nb east = 0 := by
  rw [bs_def]; simp [rayUp_east]

theorem bond_rayUp_west (G : GluePhysics Label) (nb : TTy (Section7Label Label)) :
    bondStrength (section7Physics G).interactionLaw (rayUp Label) nb west = 0 := by
  rw [bs_def]; simp [rayUp_west]

theorem bond_rayStart_north (G : GluePhysics Label) {H : TTy Label}
    {nb : TTy (Section7Label Label)} (hnb : InvTile H nb)
    (h : 0 < bondStrength (section7Physics G).interactionLaw (rayStart Label) nb north) :
    nb = rayUp Label := by
  rcases hnb with ⟨σ, rfl⟩ | rfl | rfl
  · rw [bs_def] at h
    simp only [north_opposite, rayStart_north, retag_south] at h
    rw [bond7_inr_map_inl] at h
    exact absurd h (lt_irrefl 0)
  · rw [bs_def] at h
    simp [rayStart_south] at h
  · rfl

theorem bond_rayStart_west (G : GluePhysics Label) {H : TTy Label}
    {nb : TTy (Section7Label Label)} (hnb : InvTile H nb)
    (h : 0 < bondStrength (section7Physics G).interactionLaw (rayStart Label) nb west) :
    nb = retagTile H H := by
  rcases hnb with ⟨σ, rfl⟩ | rfl | rfl
  · by_cases hσ : σ = H
    · subst hσ; rfl
    · exfalso
      rw [bs_def] at h
      simp only [west_opposite, rayStart_west] at h
      rw [retag_east_of_ne hσ, bond7_inr_map_inl] at h
      exact absurd h (lt_irrefl 0)
  · rw [bs_def] at h
    simp [rayStart_east] at h
  · rw [bs_def] at h
    simp [rayUp_east] at h

theorem bond_rayUp_north (G : GluePhysics Label) {H : TTy Label}
    {nb : TTy (Section7Label Label)} (hnb : InvTile H nb)
    (h : 0 < bondStrength (section7Physics G).interactionLaw (rayUp Label) nb north) :
    nb = rayUp Label := by
  rcases hnb with ⟨σ, rfl⟩ | rfl | rfl
  · rw [bs_def] at h
    simp only [north_opposite, rayUp_north, retag_south] at h
    rw [bond7_inr_map_inl] at h
    exact absurd h (lt_irrefl 0)
  · rw [bs_def] at h
    simp [rayStart_south] at h
  · rfl

theorem bond_rayUp_south (G : GluePhysics Label) {H : TTy Label}
    {nb : TTy (Section7Label Label)} (hnb : InvTile H nb)
    (h : 0 < bondStrength (section7Physics G).interactionLaw (rayUp Label) nb south) :
    nb = rayStart Label ∨ nb = rayUp Label := by
  rcases hnb with ⟨σ, rfl⟩ | rfl | rfl
  · exfalso
    rw [bs_def] at h
    simp only [south_opposite, rayUp_south, retag_north] at h
    rw [bond7_inr_map_inl] at h
    exact absurd h (lt_irrefl 0)
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A ray tile at `x` is supported by a run `p0 .. x` of ray tiles in its column starting with a
`rayStart` whose west neighbour is `H'`. -/
def RayWitness (H : TTy Label) (a : Raw (Section7Label Label)) (x : Pos) : Prop :=
  ∃ p0 : Pos, p0 0 = x 0 ∧ p0 1 ≤ x 1 ∧ a p0 = some (rayStart Label) ∧
    a (Position.translate west.step p0) = some (retagTile H H) ∧
    ∀ q : Pos, q 0 = x 0 → p0 1 < q 1 → q 1 ≤ x 1 → a q = some (rayUp Label)

def RayStruct (H : TTy Label) (a : Raw (Section7Label Label)) : Prop :=
  ∀ x, (a x = some (rayStart Label) ∨ a x = some (rayUp Label)) → RayWitness H a x

theorem RayWitness.mono {H : TTy Label} {a b : Raw (Section7Label Label)} {x : Pos}
    (h : RayWitness H a x) (hs : Configuration.IsSubconfiguration a b) : RayWitness H b x := by
  obtain ⟨p0, h0, h1, h2, h3, h4⟩ := h
  exact ⟨p0, h0, h1, hs _ _ h2, hs _ _ h3, fun q hq1 hq2 hq3 => hs _ _ (h4 q hq1 hq2 hq3)⟩

theorem rayStruct_rayStart_west {H : TTy Label} {a : Raw (Section7Label Label)}
    (hR : RayStruct H a) {x : Pos} (hx : a x = some (rayStart Label)) :
    a (Position.translate west.step x) = some (retagTile H H) := by
  obtain ⟨p0, h0, h1, h2, h3, h4⟩ := hR x (Or.inl hx)
  by_cases hlt : p0 1 < x 1
  · have := h4 x rfl hlt le_rfl
    rw [hx] at this
    exact absurd (Option.some.inj this) rayStart_ne_rayUp
  · have hp : p0 = x := pos_ext h0 (by omega)
    subst hp
    exact h3

theorem rayStruct_south_occupied {H : TTy Label} {a : Raw (Section7Label Label)}
    (hR : RayStruct H a) {p : Pos} (h : a (Position.translate north.step p) = some (rayUp Label)) :
    a p ≠ none := by
  obtain ⟨p0, h0, h1, h2, h3, h4⟩ := hR _ (Or.inr h)
  have hx0 : (Position.translate north.step p) 0 = p 0 := by simp [Position.translate]
  have hx1 : (Position.translate north.step p) 1 = p 1 + 1 := by
    simp [Position.translate]; omega
  rw [hx0] at h0
  rw [hx1] at h1
  by_cases hlt : p0 1 < p 1
  · have := h4 p (by omega) hlt (by rw [hx1]; omega)
    rw [this]; simp
  · by_cases heq : p0 1 = p 1
    · have hp : p0 = p := pos_ext (by omega) heq
      subst hp
      rw [h2]; simp
    · exfalso
      have hq : p0 = Position.translate north.step p := pos_ext (by omega) (by omega)
      rw [hq] at h2
      rw [h2] at h
      exact rayStart_ne_rayUp (Option.some.inj h)

theorem rayStruct_place_nonray {H : TTy Label} {a : Raw (Section7Label Label)}
    (hR : RayStruct H a) {p : Pos} (hvac : a p = none) {τ : TTy (Section7Label Label)}
    (hτ1 : τ ≠ rayStart Label) (hτ2 : τ ≠ rayUp Label) :
    RayStruct H (a.place p τ) := by
  intro x hx
  have hsub := Configuration.isSubconfiguration_place (x := τ) hvac
  by_cases hxp : x = p
  · subst hxp
    rw [Configuration.place_same] at hx
    rcases hx with hx | hx
    · exact absurd (Option.some.inj hx) hτ1
    · exact absurd (Option.some.inj hx) hτ2
  · rw [Configuration.place_of_ne _ _ hxp] at hx
    exact (hR x hx).mono hsub

end Sec7

end MW17

end

/- Lemmas.Sec7C2 -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

namespace Sec7

set_option linter.unusedSectionVars false

variable {Label : Type v} [DecidableEq Label]

theorem tr_east_0 (p : Pos) : (Position.translate east.step p) 0 = p 0 + 1 := by
  simp [Position.translate]; omega

theorem tr_west_0 (p : Pos) : (Position.translate west.step p) 0 = p 0 - 1 := by
  simp [Position.translate]; omega

theorem tr_west_1 (p : Pos) : (Position.translate west.step p) 1 = p 1 := by
  simp [Position.translate]

theorem tr_north_0 (p : Pos) : (Position.translate north.step p) 0 = p 0 := by
  simp [Position.translate]

theorem tr_south_0 (p : Pos) : (Position.translate south.step p) 0 = p 0 := by
  simp [Position.translate]

theorem tr_south_1 (p : Pos) : (Position.translate south.step p) 1 = p 1 - 1 := by
  simp [Position.translate]; omega

theorem tr_add (e : Direction 2) (w q : Pos) :
    Position.translate e.step (w + q) = w + Position.translate e.step q := by
  simp only [Position.translate]
  exact add_left_comm _ _ _

theorem west_ne (p : Pos) : Position.translate west.step p ≠ p := by
  intro h
  have := congrArg (fun z => z 0) h
  simp only [tr_west_0] at this
  omega

theorem rayStruct_place_rayStart {G : GluePhysics Label} {V : Finset (TTy Label)}
    {H : TTy Label} {a : Raw (Section7Label Label)}
    (hU : UsesOnly (section7Inventory V H) a) (hR : RayStruct H a) {p : Pos}
    (hen : EnabledAt 1 (section7Physics G).interactionLaw a p (rayStart Label)) :
    RayStruct H (a.place p (rayStart Label)) := by
  obtain ⟨hvac, e, he⟩ := (enabledAt_one_iff _ _ _ _).mp hen
  unfold SupportingSide contribution at he
  cases hnb : a (Position.translate e.step p) with
  | none => rw [hnb] at he; exact absurd he (lt_irrefl 0)
  | some nb =>
    rw [hnb] at he
    dsimp only at he
    have hinv := invTile_of_mem hU hnb
    rcases dir_cases e with rfl | rfl | rfl | rfl
    · rw [bond_rayStart_east] at he; exact absurd he (lt_irrefl 0)
    · have hb := bond_rayStart_west G hinv he
      intro x hx
      by_cases hxp : x = p
      · subst hxp
        refine ⟨x, rfl, le_rfl, by rw [Configuration.place_same], ?_,
          fun q _ h1 h2 => by omega⟩
        rw [Configuration.place_of_ne _ _ (west_ne x), hnb, hb]
      · rcases hx with hx | hx <;>
          rw [Configuration.place_of_ne _ _ hxp] at hx <;>
          exact (hR x (by tauto)).mono (Configuration.isSubconfiguration_place hvac)
    · have hb := bond_rayStart_north G hinv he
      rw [hb] at hnb
      exact absurd hvac (rayStruct_south_occupied hR hnb)
    · rw [bond_rayStart_south] at he; exact absurd he (lt_irrefl 0)

theorem rayStruct_place_rayUp {G : GluePhysics Label} {V : Finset (TTy Label)}
    {H : TTy Label} {a : Raw (Section7Label Label)}
    (hU : UsesOnly (section7Inventory V H) a) (hR : RayStruct H a) {p : Pos}
    (hen : EnabledAt 1 (section7Physics G).interactionLaw a p (rayUp Label)) :
    RayStruct H (a.place p (rayUp Label)) := by
  obtain ⟨hvac, e, he⟩ := (enabledAt_one_iff _ _ _ _).mp hen
  unfold SupportingSide contribution at he
  cases hnb : a (Position.translate e.step p) with
  | none => rw [hnb] at he; exact absurd he (lt_irrefl 0)
  | some nb =>
    rw [hnb] at he
    dsimp only at he
    have hinv := invTile_of_mem hU hnb
    rcases dir_cases e with rfl | rfl | rfl | rfl
    · rw [bond_rayUp_east] at he; exact absurd he (lt_irrefl 0)
    · rw [bond_rayUp_west] at he; exact absurd he (lt_irrefl 0)
    · have hb := bond_rayUp_north G hinv he
      rw [hb] at hnb
      exact absurd hvac (rayStruct_south_occupied hR hnb)
    · have hb := bond_rayUp_south G hinv he
      have hray : a (Position.translate south.step p) = some (rayStart Label) ∨
          a (Position.translate south.step p) = some (rayUp Label) := by
        rcases hb with hb | hb <;> rw [hb] at hnb <;> tauto
      obtain ⟨p0, h0, h1, h2, h3, h4⟩ := hR _ hray
      rw [tr_south_0] at h0
      rw [tr_south_1] at h1
      have hp0 : p0 ≠ p := fun h => by subst h; omega
      have hp0w : Position.translate west.step p0 ≠ p := fun h => by
        have := congrArg (fun z => z 0) h
        simp only [tr_west_0] at this
        omega
      intro x hx
      by_cases hxp : x = p
      · subst hxp
        refine ⟨p0, h0, by omega, by rw [Configuration.place_of_ne _ _ hp0]; exact h2,
          by rw [Configuration.place_of_ne _ _ hp0w]; exact h3, ?_⟩
        intro q hq1 hq2 hq3
        by_cases hqp : q = x
        · subst hqp; rw [Configuration.place_same]
        · have hlt : q 1 < x 1 := by
            rcases lt_or_eq_of_le hq3 with h | h
            · exact h
            · exact absurd (pos_ext (by omega) h) hqp
          rw [Configuration.place_of_ne _ _ hqp]
          exact h4 q (by rw [tr_south_0]; omega) hq2 (by rw [tr_south_1]; omega)
      · rcases hx with hx | hx <;>
          rw [Configuration.place_of_ne _ _ hxp] at hx <;>
          exact (hR x (by tauto)).mono (Configuration.isSubconfiguration_place hvac)

/-- The untagged old part of an augmented configuration, in `S`-coordinates. -/
noncomputable def oldPart (H : TTy Label) (w : Pos) (a : Raw (Section7Label Label)) :
    Raw Label :=
  fun p => (a (w + p)).bind (unretag H)

theorem oldPart_mono {H : TTy Label} {w : Pos} {a b : Raw (Section7Label Label)}
    (h : Configuration.IsSubconfiguration a b) {p : Pos} {σ : TTy Label}
    (hp : oldPart H w a p = some σ) : oldPart H w b p = some σ := by
  unfold oldPart at *
  cases hh : a (w + p) with
  | none => rw [hh] at hp; simp at hp
  | some τ =>
    rw [hh] at hp
    rw [h _ _ hh]
    exact hp

theorem oldPart_place_ray {H : TTy Label} {w : Pos} {a : Raw (Section7Label Label)} {p : Pos}
    {τ : TTy (Section7Label Label)} (hvac : a p = none)
    (hτ : τ = rayStart Label ∨ τ = rayUp Label) :
    oldPart H w (a.place p τ) = oldPart H w a := by
  funext q
  unfold oldPart
  by_cases hq : w + q = p
  · rw [hq, Configuration.place_same, hvac]
    rcases hτ with rfl | rfl
    · simp [unretag_rayStart]
    · simp [unretag_rayUp]
  · rw [Configuration.place_of_ne _ _ hq]

theorem oldPart_place_retag {H : TTy Label} {w : Pos} {a : Raw (Section7Label Label)}
    {q : Pos} {σ : TTy Label} :
    oldPart H w (a.place (w + q) (retagTile H σ)) = (oldPart H w a).place q σ := by
  funext q'
  unfold oldPart
  by_cases hq : q' = q
  · subst hq
    rw [Configuration.place_same, Configuration.place_same]
    simp [unretag_retag]
  · rw [Configuration.place_of_ne _ _ hq,
      Configuration.place_of_ne _ _ (fun h => hq (add_left_cancel h))]

theorem oldPart_seed (H : TTy Label) (w : Pos) (a : Raw Label) :
    oldPart H w ((retagAssembly H a).translate w) = a := by
  funext p
  unfold oldPart
  rw [translate_apply_add, retagAssembly_apply]
  cases a p with
  | none => rfl
  | some σ => simp [unretag_retag]

theorem tile_mem_of_retag {S : System 2 Label} {H : TTy Label}
    {a : Raw (Section7Label Label)} (hU : UsesOnly (section7Inventory S.tileSet H) a)
    {p : Pos} {σ : TTy Label} (h : a p = some (retagTile H σ)) : σ ∈ S.tileSet := by
  rcases mem_inventory_cases (hU _ _ h) with ⟨σ', hσ', hσ⟩ | h' | h'
  · rw [← retag_injective H hσ]; exact hσ'
  · exact absurd h'.symm (rayStart_ne_retag H σ)
  · exact absurd h'.symm (rayUp_ne_retag H σ)

theorem contribution_old_eq {S : System 2 Label} {H : TTy Label}
    (hin : Inert S.glue S.tileSet H) {w : Pos} {a : Raw (Section7Label Label)}
    (hU : UsesOnly (section7Inventory S.tileSet H) a) (hR : RayStruct H a) {q : Pos}
    (hvac : a (w + q) = none) {σ : TTy Label} (hσ : σ ∈ S.tileSet) (e : Direction 2) :
    contribution (section7Physics S.glue).interactionLaw a (w + q) (retagTile H σ) e =
      contribution S.glue.interactionLaw (oldPart H w a) q σ e := by
  unfold contribution
  rw [tr_add]
  have hold : oldPart H w a (Position.translate e.step q) =
      (a (w + Position.translate e.step q)).bind (unretag H) := rfl
  rw [hold]
  cases hnb : a (w + Position.translate e.step q) with
  | none => simp
  | some nb =>
    rw [Option.bind_some]
    rcases invTile_of_mem hU hnb with ⟨σ', rfl⟩ | rfl | rfl
    · rw [unretag_retag]
      exact bondStrength_retag hin hσ (tile_mem_of_retag hU hnb) e
    · rw [unretag_rayStart]
      by_cases hc : σ = H ∧ e = east
      · exfalso
        obtain ⟨rfl, rfl⟩ := hc
        have := rayStruct_rayStart_west hR hnb
        rw [show Position.translate west.step (w + Position.translate east.step q) = w + q by
          rw [← tr_add]; exact west_translate_east _] at this
        rw [hvac] at this
        exact absurd this (by simp)
      · simp [bond_retag_rayStart _ _ _ _ hc]
    · rw [unretag_rayUp]
      simp [bond_retag_rayUp]

theorem attachmentStrength_old_eq {S : System 2 Label} {H : TTy Label}
    (hin : Inert S.glue S.tileSet H) {w : Pos} {a : Raw (Section7Label Label)}
    (hU : UsesOnly (section7Inventory S.tileSet H) a) (hR : RayStruct H a) {q : Pos}
    (hvac : a (w + q) = none) {σ : TTy Label} (hσ : σ ∈ S.tileSet) :
    attachmentStrength (section7Physics S.glue).interactionLaw a (w + q) (retagTile H σ) =
      attachmentStrength S.glue.interactionLaw (oldPart H w a) q σ := by
  unfold attachmentStrength
  exact Finset.sum_congr rfl (fun e _ => contribution_old_eq hin hU hR hvac hσ e)

/-- The old part of `a` is approximated, on each finite set, by finitely produced `S`-states. -/
def OldApprox (S : System 2 Label) (H : TTy Label) (w : Pos)
    (a : Raw (Section7Label Label)) : Prop :=
  ∀ s : Finset Pos, ∃ O : S.State, S.FiniteProduces S.seedState O ∧
    (∀ p σ, O.1 p = some σ → oldPart H w a p = some σ) ∧
    ∀ p ∈ s, O.1 p = oldPart H w a p

theorem oldApprox_place_retag {S : System 2 Label} {H : TTy Label} (hT : S.temperature = 1)
    (hin : Inert S.glue S.tileSet H) {w : Pos} {a : Raw (Section7Label Label)}
    (hU : UsesOnly (section7Inventory S.tileSet H) a) (hR : RayStruct H a)
    (hO : OldApprox S H w a) {q : Pos} {σ : TTy Label} (hσ : σ ∈ S.tileSet)
    (hen : EnabledAt 1 (section7Physics S.glue).interactionLaw a (w + q) (retagTile H σ)) :
    OldApprox S H w (a.place (w + q) (retagTile H σ)) := by
  intro s
  obtain ⟨O, hOprod, hOsub, hOag⟩ :=
    hO (insert q (s ∪ Finset.univ.image (fun e : Direction 2 => Position.translate e.step q)))
  obtain ⟨hvac, hstr⟩ := hen
  have hvacO : O.1 q = none := by
    rw [hOag q (Finset.mem_insert_self _ _)]
    unfold oldPart
    rw [hvac]; rfl
  have hcan : S.CanAttach O q σ := by
    refine ⟨hσ, hvacO, ?_⟩
    rw [hT]
    have h1 : attachmentStrength S.glue.interactionLaw O.1 q σ =
        attachmentStrength S.glue.interactionLaw (oldPart H w a) q σ := by
      unfold attachmentStrength
      refine Finset.sum_congr rfl (fun e _ => ?_)
      unfold contribution
      rw [hOag _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ e))))]
    rw [h1, ← attachmentStrength_old_eq hin hU hR hvac hσ]
    exact hstr
  refine ⟨S.attachState O q σ hcan,
    Relation.ReflTransGen.tail hOprod (S.canAttach_oneStep O q σ hcan), ?_, ?_⟩
  · intro p σ' hp
    rw [System.attachState_val] at hp
    rw [oldPart_place_retag]
    by_cases hpq : p = q
    · subst hpq
      rw [Configuration.place_same] at hp ⊢
      exact hp
    · rw [Configuration.place_of_ne _ _ hpq] at hp ⊢
      exact hOsub p σ' hp
  · intro p hp
    rw [System.attachState_val, oldPart_place_retag]
    by_cases hpq : p = q
    · subst hpq
      rw [Configuration.place_same, Configuration.place_same]
    · rw [Configuration.place_of_ne _ _ hpq, Configuration.place_of_ne _ _ hpq]
      exact hOag p (Finset.mem_insert_of_mem (Finset.mem_union_left _ hp))

/-- One attachment preserves both invariants. -/
theorem inv_place {S : System 2 Label} {H : TTy Label} (hT : S.temperature = 1)
    (hin : Inert S.glue S.tileSet H) {w : Pos} {a : Raw (Section7Label Label)}
    (hU : UsesOnly (section7Inventory S.tileSet H) a) (hR : RayStruct H a)
    (hO : OldApprox S H w a) {p : Pos} {τ : TTy (Section7Label Label)}
    (hτ : τ ∈ section7Inventory S.tileSet H)
    (hen : EnabledAt 1 (section7Physics S.glue).interactionLaw a p τ) :
    OldApprox S H w (a.place p τ) ∧ RayStruct H (a.place p τ) := by
  rcases mem_inventory_cases hτ with ⟨σ, hσ, rfl⟩ | rfl | rfl
  · refine ⟨?_, rayStruct_place_nonray hR hen.1 (rayStart_ne_retag H σ).symm
      (rayUp_ne_retag H σ).symm⟩
    have hp : p = w + (p - w) := by simp
    rw [hp] at hen ⊢
    exact oldApprox_place_retag hT hin hU hR hO hσ hen
  · refine ⟨?_, rayStruct_place_rayStart hU hR hen⟩
    intro s
    obtain ⟨O, h1, h2, h3⟩ := hO s
    exact ⟨O, h1, by rw [oldPart_place_ray hen.1 (Or.inl rfl)]; exact h2,
      by intro p' hp'; rw [oldPart_place_ray hen.1 (Or.inl rfl)]; exact h3 p' hp'⟩
  · refine ⟨?_, rayStruct_place_rayUp hU hR hen⟩
    intro s
    obtain ⟨O, h1, h2, h3⟩ := hO s
    exact ⟨O, h1, by rw [oldPart_place_ray hen.1 (Or.inr rfl)]; exact h2,
      by intro p' hp'; rw [oldPart_place_ray hen.1 (Or.inr rfl)]; exact h3 p' hp'⟩

theorem inv_seed {S : System 2 Label} {H : TTy Label} (w : Pos) :
    OldApprox S H w ((retagAssembly H S.seed).translate w) ∧
      RayStruct H ((retagAssembly H S.seed).translate w) := by
  refine ⟨?_, ?_⟩
  · intro s
    refine ⟨S.seedState, Relation.ReflTransGen.refl, ?_, ?_⟩
    · intro p σ hp
      rw [oldPart_seed]; exact hp
    · intro p _
      rw [oldPart_seed]; rfl
  · intro x hx
    exfalso
    have hx' : (S.seed (x - w)).map (retagTile H) = some (rayStart Label) ∨
        (S.seed (x - w)).map (retagTile H) = some (rayUp Label) := hx
    cases hh : S.seed (x - w) with
    | none => rw [hh] at hx'; simp at hx'
    | some σ =>
      rw [hh] at hx'
      simp only [Option.map_some, Option.some.injEq] at hx'
      rcases hx' with h | h
      · exact rayStart_ne_retag H σ h.symm
      · exact rayUp_ne_retag H σ h.symm

theorem inv_of_finiteProduces (S : System 2 Label) (H : TTy Label) (w : Pos)
    (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H)
    {α : (sys7 S H w hT hin).State}
    (h : (sys7 S H w hT hin).FiniteProduces (sys7 S H w hT hin).seedState α) :
    OldApprox S H w α.1 ∧ RayStruct H α.1 := by
  change Relation.ReflTransGen (sys7 S H w hT hin).OneStep _ α at h
  induction h with
  | refl => exact inv_seed w
  | @tail before after _ hstep ih =>
    rcases ((sys7 S H w hT hin).oneStep_iff_exists_canAttach before after).mp hstep with
      ⟨p, τ, hc, rfl⟩
    rw [System.attachState_val]
    obtain ⟨htile, hen⟩ := hc
    exact inv_place hT hin before.2.1 ih.2 ih.1 htile hen

theorem inv_of_producible (S : System 2 Label) (H : TTy Label) (w : Pos)
    (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H)
    {α : (sys7 S H w hT hin).State} (h : (sys7 S H w hT hin).Producible α) :
    OldApprox S H w α.1 ∧ RayStruct H α.1 := by
  rcases h with hfin | ⟨run, rfl⟩
  · exact inv_of_finiteProduces S H w hT hin hfin
  · rw [System.OmegaSequence.limitState_val]
    have hst := fun n => inv_of_finiteProduces S H w hT hin (run.finiteProduces_state n)
    refine ⟨?_, ?_⟩
    · intro s
      obtain ⟨N, hN⟩ := run.finite_eventually_eq_limitRaw _ (s.image (fun p => w + p))
      obtain ⟨O, h1, h2, h3⟩ := (hst N).1 s
      refine ⟨O, h1, fun p σ hp => oldPart_mono (run.stage_le_limitRaw _ N) (h2 p σ hp),
        fun p hp => ?_⟩
      rw [h3 p hp]
      unfold oldPart
      rw [hN N le_rfl (w + p) (Finset.mem_image_of_mem _ hp)]
    · intro x hx
      have hx' : ∃ n, (run.state n).1 x = some (rayStart Label) ∨
          (run.state n).1 x = some (rayUp Label) := by
        rcases hx with hx | hx
        · obtain ⟨n, hn⟩ := (run.limitRaw_eq_some_iff _ x _).mp hx
          exact ⟨n, Or.inl hn⟩
        · obtain ⟨n, hn⟩ := (run.limitRaw_eq_some_iff _ x _).mp hx
          exact ⟨n, Or.inr hn⟩
      obtain ⟨n, hn⟩ := hx'
      exact ((hst n).2 x hn).mono (run.stage_le_limitRaw _ n)

end Sec7

end MW17

end

/- Lemmas.Sec7D -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

namespace Sec7

set_option linter.unusedSectionVars false

variable {Label : Type v} [DecidableEq Label]

/-- Geometric facts on an accepted input's old system. -/
structure AccGeo (S : System 2 Label) (H : TTy Label) (W Ht : ℕ) (lo : ℤ) : Prop where
  rect : ∀ a : S.State, S.Producible a → a.1.support ⊆ rectangle W Ht
  rightmost : ∀ a : S.State, S.Producible a → ∀ p, a.1 p = some H →
    ∀ q ∈ a.1.support, q 0 ≤ p 0
  hlow : ∀ a : S.State, S.Producible a → ∀ p, a.1 p = some H → lo ≤ p 0
  answer : ∀ a : S.State, S.Producible a → S.Terminal a → ∃ p, a.1 p = some H

theorem exists_terminal_ext (S : System 2 Label) {a : S.State} (ha : S.Producible a) :
    ∃ b : S.State, S.Producible b ∧ S.Terminal b ∧
      Configuration.IsSubconfiguration a.1 b.1 := by
  obtain ⟨b, hab, hb⟩ := S.exists_terminalExtension a
  exact ⟨b, System.Produces.trans S ha hab, hb, System.Produces.isSubconfiguration S hab⟩

theorem accGeo_of_bounded {Q : Type w} [Inhabited Q] [DecidableEq Q]
    {M : BoundedTM.Machine Q} {t s B : ℕ → ℕ} {F : SimulatorFamily Label} {H : TTy Label}
    (hsim : BoundedSimulation M t s B F H) {x : BoundedTM.Input} (hx : M.Accepts x) :
    AccGeo (F.system x) H (t x.length * B x.length) (B x.length)
      (((B x.length * (t x.length - 1) : ℕ) : ℤ) + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha p hp
    obtain ⟨b, hb, hbt, hsub⟩ := exists_terminal_ext _ ha
    exact ((hsim.2.2 x).2 b hb hbt).1 (Configuration.IsSubconfiguration.support_mono hsub hp)
  · intro a ha p hp q hq
    obtain ⟨b, hb, hbt, hsub⟩ := exists_terminal_ext _ ha
    obtain ⟨_, _, hiff⟩ := (hsim.2.2 x).2 b hb hbt
    exact (hiff.mpr hx).2 p (hsub _ _ hp) q (Configuration.IsSubconfiguration.support_mono hsub hq)
  · intro a ha p hp
    obtain ⟨b, hb, hbt, hsub⟩ := exists_terminal_ext _ ha
    obtain ⟨_, ⟨q, hq, hqw⟩, hiff⟩ := (hsim.2.2 x).2 b hb hbt
    have := (hiff.mpr hx).2 p (hsub _ _ hp) q hq
    have h1 := hqw.1
    omega
  · intro a ha hat
    obtain ⟨_, _, hiff⟩ := (hsim.2.2 x).2 a ha hat
    exact (hiff.mpr hx).1

theorem box_pos {Q : Type w} [Inhabited Q] [DecidableEq Q]
    {M : BoundedTM.Machine Q} {t s B : ℕ → ℕ} {F : SimulatorFamily Label} {H : TTy Label}
    (hsim : BoundedSimulation M t s B F H) (x : BoundedTM.Input) : 1 ≤ B x.length := by
  obtain ⟨b, hb, hbt, _⟩ := exists_terminal_ext (F.system x) (a := (F.system x).seedState)
    (Relation.ReflTransGen.refl |> fun h => Or.inl h)
  obtain ⟨_, ⟨q, _, hqw⟩, _⟩ := (hsim.2.2 x).2 b hb hbt
  have h := hqw.2.2.2
  have h2 := hqw.2.2.1
  omega

theorem oldPart_eq_some_iff {H : TTy Label} {w : Pos} {a : Raw (Section7Label Label)} {q : Pos}
    {σ : TTy Label} : oldPart H w a q = some σ ↔ a (w + q) = some (retagTile H σ) := by
  unfold oldPart
  constructor
  · intro h
    cases hh : a (w + q) with
    | none => rw [hh] at h; simp at h
    | some τ =>
      rw [hh] at h
      simp only [Option.bind_some] at h
      rw [retag_of_unretag h]
  · intro h
    rw [h]
    simp [unretag_retag]

theorem approx_producible {S : System 2 Label} {H : TTy Label} {w : Pos}
    {a : Raw (Section7Label Label)} (hO : OldApprox S H w a) (s : Finset Pos) :
    ∃ O : S.State, S.Producible O ∧ (∀ p σ, O.1 p = some σ → oldPart H w a p = some σ) ∧
      ∀ p ∈ s, O.1 p = oldPart H w a p := by
  obtain ⟨O, h1, h2, h3⟩ := hO s
  exact ⟨O, Or.inl h1, h2, h3⟩

section Terminal

variable {S : System 2 Label} {H : TTy Label} {W Ht : ℕ} {lo : ℤ} (hg : AccGeo S H W Ht lo)
  {w : Pos} (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H)

include hg

theorem old_rect {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    {q : Pos} {σ : TTy Label} (h : oldPart H w α.1 q = some σ) : q ∈ rectangle W Ht := by
  obtain ⟨O, hO, h1, h2⟩ := approx_producible (inv_of_producible S H w hT hin hα).1 {q}
  have : O.1 q = some σ := by rw [h2 q (Finset.mem_singleton_self q)]; exact h
  exact hg.rect O hO (by simp [Configuration.mem_support, this])

theorem old_pair {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    {q q' : Pos} {σ' : TTy Label} (h : oldPart H w α.1 q = some H)
    (h' : oldPart H w α.1 q' = some σ') : q' 0 ≤ q 0 := by
  obtain ⟨O, hO, h1, h2⟩ := approx_producible (inv_of_producible S H w hT hin hα).1 {q, q'}
  have e1 : O.1 q = some H := by
    rw [h2 q (by simp)]; exact h
  have e2 : O.1 q' = some σ' := by
    rw [h2 q' (by simp)]; exact h'
  exact hg.rightmost O hO q e1 q' (by simp [Configuration.mem_support, e2])

theorem old_H_lo {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    {q : Pos} (h : oldPart H w α.1 q = some H) : lo ≤ q 0 := by
  obtain ⟨O, hO, h1, h2⟩ := approx_producible (inv_of_producible S H w hT hin hα).1 {q}
  have e1 : O.1 q = some H := by
    rw [h2 q (by simp)]; exact h
  exact hg.hlow O hO q e1

end Terminal

end Sec7

end MW17

end

/- Lemmas.Sec7D2 -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

namespace Sec7

set_option linter.unusedSectionVars false

variable {Label : Type v} [DecidableEq Label]

theorem exists_finset_rect (W Ht : ℕ) : ∃ s : Finset Pos, ∀ p, p ∈ rectangle W Ht → p ∈ s := by
  refine ⟨(Finset.Icc (0 : ℤ) W ×ˢ Finset.Icc (0 : ℤ) Ht).image (fun ab => ![ab.1, ab.2]),
    fun p hp => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hp
  refine Finset.mem_image.mpr ⟨(p 0, p 1), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  · apply pos_ext <;> simp

theorem bond_rayStart_west_pos (G : GluePhysics Label) (H : TTy Label) :
    0 < bondStrength (section7Physics G).interactionLaw (rayStart Label) (retagTile H H) west := by
  rw [bs_def]
  simp only [west_opposite, rayStart_west, retag_east_self]
  rw [bond7_inr_self]
  exact Nat.one_pos

theorem bond_rayUp_south_start (G : GluePhysics Label) :
    0 < bondStrength (section7Physics G).interactionLaw (rayUp Label) (rayStart Label) south := by
  rw [bs_def]
  simp only [south_opposite, rayUp_south, rayStart_north]
  rw [bond7_inr_self]
  exact Nat.one_pos

theorem bond_rayUp_south_up (G : GluePhysics Label) :
    0 < bondStrength (section7Physics G).interactionLaw (rayUp Label) (rayUp Label) south := by
  rw [bs_def]
  simp only [south_opposite, rayUp_south, rayUp_north]
  rw [bond7_inr_self]
  exact Nat.one_pos

section Terminal2

variable {S : System 2 Label} {H : TTy Label} {W Ht : ℕ} {lo : ℤ} (hg : AccGeo S H W Ht lo)
  {w : Pos} (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H)

include hg

theorem no_ray {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    (hno : ∀ p, α.1 p ≠ some (retagTile H H)) (x : Pos) :
    α.1 x ≠ some (rayStart Label) ∧ α.1 x ≠ some (rayUp Label) := by
  have hR := (inv_of_producible S H w hT hin hα).2
  constructor
  · intro h
    obtain ⟨p0, _, _, _, h3, _⟩ := hR x (Or.inl h)
    exact hno _ h3
  · intro h
    obtain ⟨p0, _, _, _, h3, _⟩ := hR x (Or.inr h)
    exact hno _ h3

theorem old_eq_of_no_H {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    {O : S.State} (hO : S.Producible O)
    (h2 : ∀ p ∈ ((exists_finset_rect W Ht).choose : Finset Pos), O.1 p = oldPart H w α.1 p) :
    O.1 = oldPart H w α.1 := by
  funext p
  by_cases hp : p ∈ rectangle W Ht
  · exact h2 p ((exists_finset_rect W Ht).choose_spec p hp)
  · have a1 : O.1 p = none := by
      cases h : O.1 p with
      | none => rfl
      | some σ => exact absurd (hg.rect O hO (by simp [Configuration.mem_support, h])) hp
    have a2 : oldPart H w α.1 p = none := by
      cases h : oldPart H w α.1 p with
      | none => rfl
      | some σ => exact absurd (old_rect hg hT hin hα h) hp
    rw [a1, a2]

theorem exists_H' {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    (hterm : (sys7 S H w hT hin).Terminal α) : ∃ p, α.1 p = some (retagTile H H) := by
  by_contra hno
  push Not at hno
  have hnoray := no_ray hg hT hin hα hno
  obtain ⟨O, hO, h1, h2⟩ := approx_producible (inv_of_producible S H w hT hin hα).1
    ((exists_finset_rect W Ht).choose)
  have hOeq := old_eq_of_no_H hg hT hin hα hO h2
  have hOterm : S.Terminal O := by
    rw [S.terminal_iff_no_canAttach]
    rintro p σ ⟨hσ, hvac, hstr⟩
    have hvac' : oldPart H w α.1 p = none := by rw [← hOeq]; exact hvac
    have hv : α.1 (w + p) = none := by
      cases h : α.1 (w + p) with
      | none => rfl
      | some τ =>
        rcases invTile_of_mem α.2.1 h with ⟨σ', rfl⟩ | rfl | rfl
        · have := oldPart_eq_some_iff.mpr h
          rw [hvac'] at this
          exact absurd this (by simp)
        · exact absurd h (hnoray _).1
        · exact absurd h (hnoray _).2
    have hstr' : 1 ≤ attachmentStrength (section7Physics S.glue).interactionLaw α.1 (w + p)
        (retagTile H σ) := by
      rw [attachmentStrength_old_eq hin α.2.1 (inv_of_producible S H w hT hin hα).2 hv hσ, ← hOeq,
        ← hT]
      exact hstr
    exact ((sys7 S H w hT hin).terminal_iff_no_canAttach α).mp hterm (w + p) (retagTile H σ)
      ⟨retag_mem_inventory hσ, hv, hstr'⟩
  obtain ⟨p, hp⟩ := hg.answer O hO hOterm
  apply hno (w + p)
  apply oldPart_eq_some_iff.mp
  rw [← hOeq]; exact hp

theorem old_le {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    {pH c : Pos} {σ : TTy Label} (hpH : α.1 pH = some (retagTile H H))
    (hc : α.1 c = some (retagTile H σ)) : c 0 ≤ pH 0 := by
  have h1 : oldPart H w α.1 (pH - w) = some H :=
    oldPart_eq_some_iff.mpr (by simpa using hpH)
  have h2 : oldPart H w α.1 (c - w) = some σ :=
    oldPart_eq_some_iff.mpr (by simpa using hc)
  have := old_pair hg hT hin hα h1 h2
  simp only [Pi.sub_apply] at this
  omega

theorem H'_col {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    {pH pH' : Pos} (hpH : α.1 pH = some (retagTile H H))
    (hpH' : α.1 pH' = some (retagTile H H)) : pH' 0 = pH 0 :=
  le_antisymm (old_le hg hT hin hα hpH hpH') (old_le hg hT hin hα hpH' hpH)

theorem H'_rect {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    {pH : Pos} (hpH : α.1 pH = some (retagTile H H)) :
    (pH - w) ∈ rectangle W Ht :=
  old_rect hg hT hin hα (oldPart_eq_some_iff.mpr (by simpa using hpH))

theorem H'_lo {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    {pH : Pos} (hpH : α.1 pH = some (retagTile H H)) : lo ≤ (pH - w) 0 :=
  old_H_lo hg hT hin hα (oldPart_eq_some_iff.mpr (by simpa using hpH))

theorem ray_col {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    {pH : Pos} (hpH : α.1 pH = some (retagTile H H)) (hw1 : w 1 = 0) {x : Pos}
    (hx : α.1 x = some (rayStart Label) ∨ α.1 x = some (rayUp Label)) :
    x 0 = pH 0 + 1 ∧ 0 ≤ x 1 := by
  obtain ⟨p0, h0, h1, _, h3, _⟩ := (inv_of_producible S H w hT hin hα).2 x hx
  have hc := H'_col hg hT hin hα hpH h3
  have hr := H'_rect hg hT hin hα h3
  rw [tr_west_0] at hc
  simp only [rectangle, Set.mem_setOf_eq, Pi.sub_apply, tr_west_1] at hr
  refine ⟨by omega, by omega⟩

theorem ray_or_vacant {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    {pH : Pos} (hpH : α.1 pH = some (retagTile H H)) {c : Pos} (hc : c 0 = pH 0 + 1)
    {τ : TTy (Section7Label Label)} (h : α.1 c = some τ) :
    τ = rayStart Label ∨ τ = rayUp Label := by
  rcases invTile_of_mem α.2.1 h with ⟨σ, rfl⟩ | h' | h'
  · have := old_le hg hT hin hα hpH h
    omega
  · exact Or.inl h'
  · exact Or.inr h'

theorem ray_all {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    (hterm : (sys7 S H w hT hin).Terminal α)
    {pH : Pos} (hpH : α.1 pH = some (retagTile H H)) :
    ∀ n : ℕ, ∀ z : Pos, z 0 = pH 0 + 1 → z 1 = pH 1 + n →
      α.1 z = some (rayStart Label) ∨ α.1 z = some (rayUp Label) := by
  intro n
  induction n with
  | zero =>
    intro z hz0 hz1
    cases hv : α.1 z with
    | none =>
      exfalso
      have hwest : Position.translate west.step z = pH := by
        apply pos_ext
        · rw [tr_west_0]; omega
        · rw [tr_west_1]; simpa using hz1
      have hen : EnabledAt 1 (section7Physics S.glue).interactionLaw α.1 z (rayStart Label) :=
        enabledAt_of_bond _ _ z _ hv west (nb := retagTile H H) (by rw [hwest]; exact hpH)
          (bond_rayStart_west_pos _ _)
      exact ((sys7 S H w hT hin).terminal_iff_no_canAttach α).mp hterm z (rayStart Label)
        ⟨rayStart_mem_inventory _ _, hen⟩
    | some τ =>
      rcases ray_or_vacant hg hT hin hα hpH hz0 hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  | succ n ih =>
    intro z hz0 hz1
    have hs0 : (Position.translate south.step z) 0 = pH 0 + 1 := by rw [tr_south_0]; exact hz0
    have hs1 : (Position.translate south.step z) 1 = pH 1 + n := by
      rw [tr_south_1, hz1]; push_cast; ring
    have hray := ih _ hs0 hs1
    cases hv : α.1 z with
    | none =>
      exfalso
      have hen : EnabledAt 1 (section7Physics S.glue).interactionLaw α.1 z (rayUp Label) := by
        rcases hray with hr | hr
        · exact enabledAt_of_bond _ _ z _ hv south hr (bond_rayUp_south_start _)
        · exact enabledAt_of_bond _ _ z _ hv south hr (bond_rayUp_south_up _)
      exact ((sys7 S H w hT hin).terminal_iff_no_canAttach α).mp hterm z (rayUp Label)
        ⟨rayUp_mem_inventory _ _, hen⟩
    | some τ =>
      rcases ray_or_vacant hg hT hin hα hpH hz0 hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

end Terminal2

end Sec7

end MW17

end

/- Lemmas.Sec7E1 -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

namespace Sec7

theorem ediv_eq_iff_bounds {z c j : ℤ} (hc : 0 < c) : z / c = j ↔ j * c ≤ z ∧ z < (j + 1) * c := by
  constructor
  · intro h
    have h1 := Int.mul_ediv_add_emod z c
    have h2 := Int.emod_nonneg z hc.ne'
    have h3 := Int.emod_lt_of_pos z hc
    subst h
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · have : z / c < j + 1 := (Int.ediv_lt_iff_lt_mul hc).mpr h2
      omega
    · exact (Int.le_ediv_iff_mul_le hc).mpr h1

/-- The positional arithmetic of the final slab, for both parities of `t`.
`pH0 - w0` is the old column of the answer tile, in the final window. -/
theorem arith_cols {B t N : ℕ} (hB : 1 ≤ B) (ht : 2 ≤ t) (hN : N + 1 = t / 2) {w0 pH0 : ℤ}
    (hw : (t % 2 = 0 ∧ w0 = B) ∨ (t % 2 = 1 ∧ w0 = 0))
    (hlo : ((B * (t - 1) : ℕ) : ℤ) + 1 ≤ pH0 - w0) (hhi : pH0 - w0 < ((t * B : ℕ) : ℤ)) :
    ((N : ℤ) + 1) * (2 * B) ≤ pH0 + 1 ∧ pH0 + 1 < ((N : ℤ) + 1 + 1) * (2 * B) ∧
    (∀ c0 : ℤ, 0 ≤ c0 - w0 → c0 - w0 < ((t * B : ℕ) : ℤ) → 0 ≤ c0 ∧ c0 < ((N : ℤ) + 1 + 1) * (2 * B)) ∧
    (∀ s0 : ℤ, 0 ≤ s0 → s0 < B → 0 ≤ w0 + s0 ∧ w0 + s0 < 2 * B) := by
  have hBt : B * (t - 1) + B = t * B := by
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have hBt' : ((B * (t - 1) : ℕ) : ℤ) + B = ((t * B : ℕ) : ℤ) := by
    rw [← Nat.cast_add, hBt]
  obtain ⟨k, hk⟩ := Nat.even_or_odd' t
  have hNk : (N : ℤ) + 1 = k := by omega
  rw [hNk]
  rcases hk with hk | hk
  · have hw' : w0 = B := by omega
    have hP : ((t * B : ℕ) : ℤ) = 2 * (k * B) := by rw [hk]; push_cast; ring
    refine ⟨by nlinarith, by nlinarith, fun c0 h1 h2 => ?_, fun s0 h1 h2 => ?_⟩
    · constructor <;> nlinarith
    · constructor <;> omega
  · have hw' : w0 = 0 := by omega
    have hP : ((t * B : ℕ) : ℤ) = 2 * (k * B) + B := by rw [hk]; push_cast; ring
    refine ⟨by nlinarith, by nlinarith, fun c0 h1 h2 => ?_, fun s0 h1 h2 => ?_⟩
    · constructor <;> nlinarith
    · constructor <;> omega

end Sec7

end MW17

end

/- Lemmas.Sec7E2 -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

namespace Sec7

set_option linter.unusedSectionVars false

variable {Label : Type v} [DecidableEq Label]

theorem adjacent_col {b c : Pos} (h : Adjacent b c) : c 0 ≤ b 0 + 1 := by
  obtain ⟨e, rfl⟩ := h
  rcases dir_cases e with rfl | rfl | rfl | rfl
  · rw [tr_east_0]
  · rw [tr_west_0]; omega
  · rw [tr_north_0]; omega
  · rw [tr_south_0]; omega

theorem exists_col_of_connected {τ : Type*} {a : Configuration Pos τ}
    (h : ConnectedWithin Adjacent a.support) {x y : Pos} (hx : x ∈ a.support)
    (hy : y ∈ a.support) {j : ℤ} (h1 : x 0 ≤ j) (h2 : j ≤ y 0) :
    ∃ z ∈ a.support, z 0 = j := by
  have hp := h hx hy
  induction hp with
  | refl => exact ⟨x, hx, by omega⟩
  | @tail b c _ hbc ih =>
    by_cases hj : j ≤ b 0
    · exact ih hbc.1 hj
    · have := adjacent_col hbc.2.2
      exact ⟨c, hbc.2.1, by omega⟩

theorem blockIndex_eq_of {m : ℕ+} {B : ℕ} (hm : (m : ℕ) = 2 * B) (c q : Pos)
    (h0 : q 0 * (2 * B) ≤ c 0 ∧ c 0 < (q 0 + 1) * (2 * B))
    (h1 : q 1 * (2 * B) ≤ c 1 ∧ c 1 < (q 1 + 1) * (2 * B)) (hB : 1 ≤ B) :
    blockIndex m c = q := by
  have hsc : scaleInt m = 2 * (B : ℤ) := by unfold scaleInt; rw [hm]; push_cast; ring
  have hpos : (0 : ℤ) < 2 * B := by omega
  funext i
  fin_cases i
  · show Int.ediv (c 0) (scaleInt m) = q 0
    rw [hsc]
    exact (ediv_eq_iff_bounds hpos).mpr h0
  · show Int.ediv (c 1) (scaleInt m) = q 1
    rw [hsc]
    exact (ediv_eq_iff_bounds hpos).mpr h1

theorem bounds_of_blockIndex {m : ℕ+} {B : ℕ} (hm : (m : ℕ) = 2 * B) (c q : Pos)
    (h : blockIndex m c = q) (hB : 1 ≤ B) :
    (q 0 * (2 * B) ≤ c 0 ∧ c 0 < (q 0 + 1) * (2 * B)) ∧
    (q 1 * (2 * B) ≤ c 1 ∧ c 1 < (q 1 + 1) * (2 * B)) := by
  have hsc : scaleInt m = 2 * (B : ℤ) := by unfold scaleInt; rw [hm]; push_cast; ring
  have hpos : (0 : ℤ) < 2 * B := by omega
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  change Int.ediv (c 0) (scaleInt m) = q 0 at e0
  change Int.ediv (c 1) (scaleInt m) = q 1 at e1
  rw [hsc] at e0 e1
  exact ⟨(ediv_eq_iff_bounds hpos).mp e0, (ediv_eq_iff_bounds hpos).mp e1⟩

theorem lt_of_bounds {a b c : ℤ} (hc : 0 < c) (h : a * c < b * c) : a < b :=
  lt_of_mul_lt_mul_right h hc.le

section Blocks

variable {S : System 2 Label} {H : TTy Label} {t B N : ℕ} {w : Pos}
  (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H)

theorem occupied_iff_shape (hB : 1 ≤ B) (ht : 2 ≤ t) (hN : N + 1 = t / 2)
    (hw : (t % 2 = 0 ∧ w 0 = B) ∨ (t % 2 = 1 ∧ w 0 = 0)) (hw1 : w 1 = 0)
    (hg : AccGeo S H (t * B) B (((B * (t - 1) : ℕ) : ℤ) + 1))
    (hseed : S.seed.support ⊆ rectangle B B)
    {α : (sys7 S H w hT hin).State} (hα : (sys7 S H w hT hin).Producible α)
    (hterm : (sys7 S H w hT hin).Terminal α) (m : ℕ+) (hm : (m : ℕ) = 2 * B) (q : Pos) :
    OccupiedBlock m α.1 q ↔ q ∈ FlippedL.shape N := by
  obtain ⟨pH, hpH⟩ := exists_H' hg hT hin hα hterm
  have hrect := H'_rect hg hT hin hα hpH
  have hlo := H'_lo hg hT hin hα hpH
  simp only [rectangle, Set.mem_setOf_eq, Pi.sub_apply] at hrect hlo
  obtain ⟨hX1, hX2, hold, hseedcols⟩ := arith_cols hB ht hN hw hlo hrect.2.1
  have hpos : (0 : ℤ) < 2 * B := by omega
  have hpH1 : 0 ≤ pH 1 ∧ pH 1 < B := by omega
  rw [occupiedBlock_iff_exists_physical]
  simp only [FlippedL.shape, Set.mem_setOf_eq]
  constructor
  · rintro ⟨c, hc, hcs⟩
    rw [mem_cells_iff] at hc
    obtain ⟨⟨hb0, hb0'⟩, hb1, hb1'⟩ := bounds_of_blockIndex hm c q hc hB
    obtain ⟨τ, hτ⟩ : ∃ τ, α.1 c = some τ := by
      cases h : α.1 c with
      | none => exact absurd h hcs
      | some τ => exact ⟨τ, rfl⟩
    rcases invTile_of_mem α.2.1 hτ with ⟨σ, rfl⟩ | rfl | rfl
    · have hr := old_rect hg hT hin hα (oldPart_eq_some_iff.mpr (by simpa using hτ) :
        oldPart H w α.1 (c - w) = some σ)
      simp only [rectangle, Set.mem_setOf_eq, Pi.sub_apply] at hr
      obtain ⟨hc0, hc0'⟩ := hold (c 0) (by omega) hr.2.1
      have hq1 : q 1 = 0 := by
        have a1 : q 1 < 1 := lt_of_bounds hpos (by linarith [hr.2.2.1, hr.2.2.2])
        have a2 : 0 < q 1 + 1 := lt_of_bounds hpos (by linarith [hr.2.2.1, hr.2.2.2])
        omega
      have a1 : q 0 < (N : ℤ) + 1 + 1 := lt_of_bounds hpos (lt_of_le_of_lt hb0 hc0')
      have a2 : 0 < q 0 + 1 := lt_of_bounds hpos (by linarith)
      left
      exact ⟨hq1, by omega, by omega⟩
    · have hcol := ray_col hg hT hin hα hpH hw1 (Or.inl hτ)
      right
      have a1 : q 0 < (N : ℤ) + 1 + 1 := lt_of_bounds hpos (by rw [← hcol.1] at hX2; omega)
      have a2 : (N : ℤ) + 1 < q 0 + 1 := lt_of_bounds hpos (by rw [hcol.1] at hb0'; omega)
      have a3 : 0 < q 1 + 1 := lt_of_bounds hpos (by linarith [hcol.2])
      exact ⟨by omega, by omega⟩
    · have hcol := ray_col hg hT hin hα hpH hw1 (Or.inr hτ)
      right
      have a1 : q 0 < (N : ℤ) + 1 + 1 := lt_of_bounds hpos (by rw [← hcol.1] at hX2; omega)
      have a2 : (N : ℤ) + 1 < q 0 + 1 := lt_of_bounds hpos (by rw [hcol.1] at hb0'; omega)
      have a3 : 0 < q 1 + 1 := lt_of_bounds hpos (by linarith [hcol.2])
      exact ⟨by omega, by omega⟩
  · intro hq
    have hray : ∀ y : ℤ, pH 1 ≤ y → ∃ c : Pos, c ∈ α.1.support ∧ c 0 = pH 0 + 1 ∧ c 1 = y := by
      intro y hy
      refine ⟨![pH 0 + 1, y], ?_, by simp, by simp⟩
      have := ray_all hg hT hin hα hterm hpH (y - pH 1).toNat ![pH 0 + 1, y] (by simp)
        (by simp; omega)
      rw [Configuration.mem_support]
      rcases this with h | h <;> rw [h] <;> simp
    by_cases hq0 : q 0 = (N : ℤ) + 1
    · have hq1 : 0 ≤ q 1 := by rcases hq with h | h <;> omega
      by_cases hq1' : q 1 = 0
      · obtain ⟨c, hcs, hc0, hc1⟩ := hray (pH 1) le_rfl
        refine ⟨c, (mem_cells_iff _ _ _).mpr (blockIndex_eq_of hm c q ?_ ?_ hB), hcs⟩
        · rw [hq0, hc0]; exact ⟨hX1, hX2⟩
        · rw [hq1', hc1]; constructor <;> linarith
      · have hq2 : 1 ≤ q 1 := by omega
        obtain ⟨c, hcs, hc0, hc1⟩ := hray (q 1 * (2 * B))
          (by have := le_mul_of_one_le_left hpos.le hq2; linarith)
        refine ⟨c, (mem_cells_iff _ _ _).mpr (blockIndex_eq_of hm c q ?_ ?_ hB), hcs⟩
        · rw [hq0, hc0]; exact ⟨hX1, hX2⟩
        · rw [hc1]; constructor
          · exact le_rfl
          · linarith
    · have hq' : q 1 = 0 ∧ 0 ≤ q 0 ∧ q 0 ≤ (N : ℤ) := by
        rcases hq with ⟨a, b, c⟩ | ⟨a, b⟩
        · exact ⟨a, b, by omega⟩
        · exact absurd a hq0
      obtain ⟨hq1, hq00, hq0N⟩ := hq'
      obtain ⟨s, hs⟩ := S.seed_isAssembly.1
      have hsr := hseed hs
      simp only [rectangle, Set.mem_setOf_eq] at hsr
      have hseedsub : Configuration.IsSubconfiguration (sys7 S H w hT hin).seedState.1 α.1 :=
        System.Produces.isSubconfiguration _ hα
      have hcellS : α.1 (w + s) ≠ none := by
        have hs' : S.seed s ≠ none := hs
        cases h : S.seed s with
        | none => exact absurd h hs'
        | some σ =>
          have : (sys7 S H w hT hin).seedState.1 (w + s) = some (retagTile H σ) := by
            show ((retagAssembly H S.seed).translate w) (w + s) = _
            rw [translate_apply_add, retagAssembly_apply, h]; rfl
          rw [hseedsub _ _ this]; simp
      by_cases hq00' : q 0 = 0
      · obtain ⟨hs0, hs0'⟩ := hseedcols (s 0) hsr.1 hsr.2.1
        refine ⟨w + s, (mem_cells_iff _ _ _).mpr (blockIndex_eq_of hm _ q ?_ ?_ hB), hcellS⟩
        · rw [hq00']; simp only [Pi.add_apply]; constructor <;> linarith
        · rw [hq1]; simp only [Pi.add_apply]; constructor <;> linarith
      · have hj : 1 ≤ q 0 := by omega
        have hqN : q 0 * (2 * B) ≤ (N : ℤ) * (2 * B) := mul_le_mul_of_nonneg_right hq0N hpos.le
        have hx0 := hseedcols (s 0) hsr.1 hsr.2.1
        obtain ⟨z, hzs, hz0⟩ := exists_col_of_connected α.2.2.1.2 (x := w + s) (y := pH)
          hcellS (by rw [Configuration.mem_support, hpH]; simp) (j := q 0 * (2 * B))
          (by simp only [Pi.add_apply]
              have := le_mul_of_one_le_left hpos.le hj
              linarith)
          (by linarith)
        obtain ⟨τ, hτ⟩ : ∃ τ, α.1 z = some τ := by
          cases h : α.1 z with
          | none => exact absurd h hzs
          | some τ => exact ⟨τ, rfl⟩
        have hzold : ∃ σ, τ = retagTile H σ := by
          rcases invTile_of_mem α.2.1 hτ with h | rfl | rfl
          · exact h
          · exfalso
            have := (ray_col hg hT hin hα hpH hw1 (Or.inl hτ)).1
            linarith
          · exfalso
            have := (ray_col hg hT hin hα hpH hw1 (Or.inr hτ)).1
            linarith
        obtain ⟨σ, rfl⟩ := hzold
        have hr := old_rect hg hT hin hα (oldPart_eq_some_iff.mpr (by simpa using hτ) :
          oldPart H w α.1 (z - w) = some σ)
        simp only [rectangle, Set.mem_setOf_eq, Pi.sub_apply] at hr
        refine ⟨z, (mem_cells_iff _ _ _).mpr (blockIndex_eq_of hm z q ?_ ?_ hB), hzs⟩
        · rw [hz0]; constructor
          · exact le_rfl
          · linarith
        · rw [hq1]; constructor <;> linarith

end Blocks

end Sec7

end MW17

end

/- lemmas.NLarge -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w x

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

end FlippedL

end MW17

end

/- lemmas.Alive -/

section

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

/- lemmas.Term -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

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

section Routes

variable {Label : Type v} [DecidableEq Label]

variable {S : System 2 Label} {N : ℕ} {m : ℕ+}
  {R : Representation 2 2 m (TileType 2 (GluePort Label))
    (TileType 2 (GluePort (FlippedL.Label.{u} N)))}
  (hcore : Simulation.ProductionCore R (SliceEmbedding.sameDimension 2) S
    (FlippedL.system.{u} N))

include hcore

end Routes

namespace Proofs

end Proofs

end MW17

end

/- Lemmas.Sec7E3 -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

namespace Sec7

theorem lpos_mem_shape' (N n : ℕ) : FlippedL.lpos N n ∈ FlippedL.shape N := by
  change
    ((FlippedL.lpos N n) 1 = 0 ∧ 0 ≤ (FlippedL.lpos N n) 0 ∧ (FlippedL.lpos N n) 0 ≤ (N : ℤ) + 1) ∨
    ((FlippedL.lpos N n) 0 = (N : ℤ) + 1 ∧ 0 ≤ (FlippedL.lpos N n) 1)
  rcases FlippedL.lpos_coords N n with ⟨hn, hx, hy⟩ | ⟨hn, hx, hy⟩
  · exact Or.inl ⟨hy, by omega, by omega⟩
  · exact Or.inr ⟨hx, by omega⟩

theorem exists_lpos_of_mem_shape' (N : ℕ) {p : Pos} (hp : p ∈ FlippedL.shape N) :
    ∃ n : ℕ, p = FlippedL.lpos N n := by
  change (p 1 = 0 ∧ 0 ≤ p 0 ∧ p 0 ≤ (N : ℤ) + 1) ∨ (p 0 = (N : ℤ) + 1 ∧ 0 ≤ p 1) at hp
  rcases hp with ⟨hy, hx0, hxN⟩ | ⟨hx, hy0⟩
  · let n : ℕ := Int.toNat (p 0)
    have hnCast : (n : ℤ) = p 0 := by
      dsimp [n]
      exact Int.toNat_of_nonneg hx0
    have hnLe : n ≤ N + 1 := by
      exact_mod_cast (show (n : ℤ) ≤ (N : ℤ) + 1 by omega)
    refine ⟨n, FlippedL.eq_lpos_of N (Or.inl ⟨hnLe, ?_, hy⟩)⟩
    exact hnCast.symm
  · by_cases hyZero : p 1 = 0
    · refine ⟨N + 1, FlippedL.eq_lpos_of N (Or.inl ⟨by omega, ?_, hyZero⟩)⟩
      simpa only [Nat.cast_add, Nat.cast_one] using hx
    · let y : ℕ := Int.toNat (p 1)
      have hyCast : (y : ℤ) = p 1 := by
        dsimp [y]
        exact Int.toNat_of_nonneg hy0
      have hyPos : 0 < y := by omega
      let n : ℕ := N + 1 + y
      refine ⟨n, FlippedL.eq_lpos_of N (Or.inr ⟨?_, hx, ?_⟩)⟩
      · dsimp [n]
        omega
      · dsimp [n]
        push_cast
        omega

theorem target_terminal_support (N : ℕ) {τ : (FlippedL.system.{u} N).State}
    (hτ : (FlippedL.system.{u} N).Producible τ) (hterm : (FlippedL.system.{u} N).Terminal τ) :
    τ.1.support = FlippedL.shape N := by
  apply Set.ext
  intro p
  constructor
  · intro hp
    change τ.1 p ≠ none at hp
    obtain ⟨tile, htile⟩ := Option.ne_none_iff_exists'.mp hp
    obtain ⟨n, hpEq, _, _⟩ := FlippedL.tinv_of_producible N hτ p tile htile
    rw [hpEq]
    exact lpos_mem_shape' N n
  · intro hp
    obtain ⟨n, hpEq⟩ := exists_lpos_of_mem_shape' N hp
    change τ.1 p ≠ none
    rw [hpEq]
    exact FlippedL.terminal_full_all N hτ hterm n

theorem targetShapes_eq (N : ℕ) : TargetTerminalShapes.{u} N = {FlippedL.shape N} := by
  ext D
  simp only [TargetTerminalShapes, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, hb, hbt, rfl⟩
    exact target_terminal_support N hb hbt
  · rintro rfl
    obtain ⟨b, hb, hbt⟩ := (FlippedL.system.{u} N).exists_terminalExtension
      (FlippedL.system.{u} N).seedState
    exact ⟨b, hb, hbt, target_terminal_support N hb hbt⟩

open Classical in
/-- The footnote-35 decoder: nonempty content decodes to a fixed target tile. -/
noncomputable def constDecoder (m : ℕ+) (A B : Type*) (target : B) :
    Representation 2 2 m A B where
  decode c := if c.support.Nonempty then some target else none
  valid := by
    intro small large target' hsub h
    by_cases hs : small.support.Nonempty
    · have hl : large.support.Nonempty :=
        hs.mono (Configuration.IsSubconfiguration.support_mono hsub)
      rw [if_pos hs] at h
      rw [if_pos hl]
      exact h
    · rw [if_neg hs] at h
      exact absurd h (by simp)

theorem constDecoder_decode_of_nonempty {m : ℕ+} {A B : Type*} (target : B)
    {c : Content 2 m A} (h : c.support.Nonempty) : (constDecoder m A B target).decode c = some target := by
  classical
  unfold constDecoder
  simp only
  rw [if_pos h]

theorem constDecoder_spec (m : ℕ+) (A B : Type*) (target : B) :
    ConstantOccupancyDecoder (constDecoder m A B target) target := by
  refine ⟨?_, fun c hc => constDecoder_decode_of_nonempty target hc⟩
  unfold Representation.EmptyUndefined constDecoder
  simp only
  rw [if_neg]
  rintro ⟨x, hx⟩
  exact hx rfl

theorem mem_represented_const (m : ℕ+) (A B : Type*) (target : B)
    (a : Configuration (Geometry.Position 2) A) (q : Pos) :
    q ∈ ((constDecoder m A B target).represented (SliceEmbedding.sameDimension 2) a).support ↔
      OccupiedBlock m a q := by
  rw [Representation.mem_represented_support_iff]
  simp only [SliceEmbedding.sameDimension_embed]
  constructor
  · rintro ⟨t, ht⟩
    by_contra hne
    have : (constDecoder m A B target).decode (extract m a q) = none := by
      classical
      unfold constDecoder
      simp only
      exact if_neg hne
    rw [this] at ht
    exact absurd ht (by simp)
  · intro h
    exact ⟨target, constDecoder_decode_of_nonempty target h⟩

theorem seedShape_of {L : Type v} [DecidableEq L] (S' : System 2 L) (N : ℕ) (m : ℕ+)
    (hocc : ∀ q, OccupiedBlock m S'.seed q ↔ q = Position.origin) :
    SeedShapeMatches.{u} S' N m
      (constDecoder m (TTy L) (TTy (FlippedL.Label.{u} N)) (FlippedL.seedTile.{u} N)) := by
  unfold SeedShapeMatches
  have : (FlippedL.seed.{u} N).support = {Position.origin} := by
    unfold FlippedL.seed
    exact System.SingletonRoot.raw_support _ _
  rw [this]
  ext q
  rw [mem_represented_const, hocc]
  simp

theorem equivShapes_of {L : Type v} [DecidableEq L] (S' : System 2 L) (N : ℕ) (m : ℕ+)
    (hocc : ∀ a : S'.State, S'.Producible a → S'.Terminal a →
      ∀ q, OccupiedBlock m a.1 q ↔ q ∈ FlippedL.shape N) :
    EquivalentTerminalShapes.{u} S' N m
      (constDecoder m (TTy L) (TTy (FlippedL.Label.{u} N)) (FlippedL.seedTile.{u} N)) := by
  unfold EquivalentTerminalShapes
  rw [targetShapes_eq]
  ext D
  simp only [RepresentedTerminalShapes, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, hp, ht, rfl⟩
    ext q
    rw [mem_represented_const, hocc a hp ht q]
  · rintro rfl
    obtain ⟨b, hb, hbt⟩ := S'.exists_terminalExtension S'.seedState
    refine ⟨b, hb, hbt, ?_⟩
    ext q
    rw [mem_represented_const, hocc b hb hbt q]

end Sec7

end MW17

end

/- Lemmas.Sec7F -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

namespace Sec7

set_option linter.unusedSectionVars false

variable {Label : Type v} [DecidableEq Label]

theorem parityShift_facts (t B : ℕ) :
    ((t % 2 = 0 ∧ (parityShift t B) 0 = B) ∨ (t % 2 = 1 ∧ (parityShift t B) 0 = 0)) ∧
      (parityShift t B) 1 = 0 := by
  unfold parityShift
  by_cases h : t % 2 = 0
  · simp [h]
  · refine ⟨Or.inr ⟨by omega, ?_⟩, ?_⟩ <;> simp [h]

theorem inert_system {Q : Type w} [Inhabited Q] [DecidableEq Q]
    {M : BoundedTM.Machine Q} {t s B : ℕ → ℕ}
    {F : SimulatorFamily Label} {H : TTy Label}
    (hsim : BoundedSimulation M t s B F H) (haccepts : ∃ x : BoundedTM.Input, M.Accepts x)
    (x : BoundedTM.Input) : Inert (F.system x).glue (F.system x).tileSet H := by
  have := inert_of_accepted hsim haccepts
  rw [F.same_glue x, F.same_tileSet x]
  exact this

theorem seedOcc {S : System 2 Label} {H : TTy Label} {B : ℕ} {w : Pos}
    (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H)
    (hB : 1 ≤ B) (hw : w 0 = 0 ∨ w 0 = B) (hw1 : w 1 = 0)
    (hseed : S.seed.support ⊆ rectangle B B) (m : ℕ+) (hm : (m : ℕ) = 2 * B) (q : Pos) :
    OccupiedBlock m (sys7 S H w hT hin).seed q ↔ q = Position.origin := by
  have hpos : (0 : ℤ) < 2 * B := by omega
  rw [occupiedBlock_iff_exists_physical]
  constructor
  · rintro ⟨c, hc, hcs⟩
    rw [mem_cells_iff] at hc
    obtain ⟨⟨hb0, hb0'⟩, hb1, hb1'⟩ := bounds_of_blockIndex hm c q hc hB
    have hcs' : S.seed (c - w) ≠ none := by
      have h1 : (sys7 S H w hT hin).seed c ≠ none := hcs
      have h2 : (retagAssembly H S.seed) (c - w) ≠ none := h1
      rw [retagAssembly_apply] at h2
      intro h
      rw [h] at h2
      exact h2 rfl
    have hr := hseed hcs'
    simp only [rectangle, Set.mem_setOf_eq, Pi.sub_apply] at hr
    have a1 : q 0 < 1 := lt_of_bounds hpos (by rcases hw with h | h <;> linarith [hr.2.1])
    have a2 : 0 < q 0 + 1 := lt_of_bounds hpos (by rcases hw with h | h <;> linarith [hr.1])
    have a3 : q 1 < 1 := lt_of_bounds hpos (by linarith [hr.2.2.2])
    have a4 : 0 < q 1 + 1 := lt_of_bounds hpos (by linarith [hr.2.2.1])
    apply pos_ext
    · simp [Position.origin]; omega
    · simp [Position.origin]; omega
  · rintro rfl
    obtain ⟨s, hs⟩ := S.seed_isAssembly.1
    have hsr := hseed hs
    simp only [rectangle, Set.mem_setOf_eq] at hsr
    have hcell : (sys7 S H w hT hin).seed (w + s) ≠ none := by
      have hs' : S.seed s ≠ none := hs
      cases h : S.seed s with
      | none => exact absurd h hs'
      | some σ =>
        show ((retagAssembly H S.seed).translate w) (w + s) ≠ none
        rw [translate_apply_add, retagAssembly_apply, h]
        simp
    refine ⟨w + s, (mem_cells_iff _ _ _).mpr (blockIndex_eq_of hm _ _ ?_ ?_ hB), hcell⟩
    · simp only [Position.origin, Pi.add_apply, Pi.zero_apply]
      rcases hw with h | h <;> constructor <;> linarith [hsr.1, hsr.2.1]
    · simp only [Position.origin, Pi.add_apply, Pi.zero_apply]
      constructor <;> linarith [hsr.2.2.1, hsr.2.2.2]

theorem sys7_shape_conclusion {S : System 2 Label} {H : TTy Label} {t B N : ℕ} {w : Pos}
    (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H)
    (hB : 1 ≤ B) (ht : 2 ≤ t) (hN : N + 1 = t / 2)
    (hw : (t % 2 = 0 ∧ w 0 = B) ∨ (t % 2 = 1 ∧ w 0 = 0)) (hw1 : w 1 = 0)
    (hg : AccGeo S H (t * B) B (((B * (t - 1) : ℕ) : ℤ) + 1))
    (hseed : S.seed.support ⊆ rectangle B B) (m : ℕ+) (hm : (m : ℕ) = 2 * B) :
    SeedShapeMatches.{u} (sys7 S H w hT hin) N m
      (constDecoder m (TTy (Section7Label Label)) (TTy (FlippedL.Label.{u} N))
        (FlippedL.seedTile.{u} N)) ∧
    EquivalentTerminalShapes.{u} (sys7 S H w hT hin) N m
      (constDecoder m (TTy (Section7Label Label)) (TTy (FlippedL.Label.{u} N))
        (FlippedL.seedTile.{u} N)) := by
  refine ⟨seedShape_of _ N m (seedOcc hT hin hB ?_ hw1 hseed m hm), ?_⟩
  · rcases hw with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inr h
    · exact Or.inl h
  · exact equivShapes_of _ N m (fun a hp ht' q =>
      occupied_iff_shape hT hin hB ht hN hw hw1 hg hseed hp ht' m hm q)

/-- The uniform augmented family. -/
noncomputable def augFamily {Q : Type w} [Inhabited Q] [DecidableEq Q]
    {M : BoundedTM.Machine Q} {t s B : ℕ → ℕ}
    {F : SimulatorFamily Label} {H : TTy Label}
    (hsim : BoundedSimulation M t s B F H) (haccepts : ∃ x : BoundedTM.Input, M.Accepts x) :
    SimulatorFamily (Section7Label Label) where
  glue := section7Physics F.glue
  tileSet := section7Inventory F.tileSet H
  system := fun x => sys7 (F.system x) H (parityShift (t x.length) (B x.length))
    (F.temperatureOne x) (inert_system hsim haccepts x)
  same_glue := fun x => by
    show section7Physics (F.system x).glue = _
    rw [F.same_glue x]
  same_tileSet := fun x => by
    show section7Inventory (F.system x).tileSet H = _
    rw [F.same_tileSet x]
  temperatureOne := fun _ => rfl

theorem section7_reduction_core
    {Q : Type w} [Inhabited Q] [DecidableEq Q]
    (M : BoundedTM.Machine Q) (t s B : ℕ → ℕ)
    {Label : Type v} [DecidableEq Label]
    (F : SimulatorFamily Label) (H : TTy Label)
    (hsim : BoundedSimulation M t s B F H)
    (haccepts : ∃ x : BoundedTM.Input, M.Accepts x) :
    ∃ F' : SimulatorFamily (Section7Label Label),
      IsSection7Augmentation F H t B F' ∧
      F'.tileSet.card ≤ F.tileSet.card + 2 ∧
      ∀ x : BoundedTM.Input, M.Accepts x → 2 ≤ t x.length →
        ∃ N : ℕ, ∃ m : ℕ+,
        ∃ R : Representation 2 2 m
          (TTy (Section7Label Label))
          (TTy (FlippedL.Label.{u} N)),
          (m : ℕ) = 2 * B x.length ∧
          N + 1 = t x.length / 2 ∧
          ConstantOccupancyDecoder R (FlippedL.seedTile.{u} N) ∧
          SeedShapeMatches (F'.system x) N m R ∧
          EquivalentTerminalShapes (F'.system x) N m R := by
  refine ⟨augFamily hsim haccepts, ⟨rfl, rfl, fun x => rfl⟩, ?_, ?_⟩
  · show (section7Inventory F.tileSet H).card ≤ F.tileSet.card + 2
    unfold section7Inventory
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_le_two)
  · intro x hx ht
    have hB := box_pos hsim x
    have hg := accGeo_of_bounded hsim hx
    obtain ⟨hwc, hw1⟩ := parityShift_facts (t x.length) (B x.length)
    have hN : (t x.length / 2 - 1) + 1 = t x.length / 2 := by omega
    obtain ⟨hs1, hs2⟩ := sys7_shape_conclusion.{u} (F.temperatureOne x)
      (inert_system hsim haccepts x) hB ht hN hwc hw1 hg (hsim.2.2 x).1
      ⟨2 * B x.length, by omega⟩ rfl
    exact ⟨t x.length / 2 - 1, ⟨2 * B x.length, by omega⟩,
      constDecoder _ _ _ (FlippedL.seedTile.{u} _), rfl, hN, constDecoder_spec _ _ _ _, hs1, hs2⟩

end Sec7

end MW17

end

/- Thm_MW17_thm12 -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

namespace BoundedTM

open Turing

end BoundedTM

/-- Corrected Section 7 reduction.

Source: MW17 §7, with the agreed `2B` scale and parity translation repair.
Reading merge: B's uniform augmented family, A's accepted-input scope.

For every accepted selected input with prescribed time at least two, the one
uniform augmented inventory has an exact constant-occupancy representation of
`T_N`, where `N+1=floor(t/2)`. -/
theorem section7_shape_reduction_proof
    {Q : Type w} [Inhabited Q] [DecidableEq Q]
    (M : BoundedTM.Machine Q) (t s B : ℕ → ℕ)
    {Label : Type v} [DecidableEq Label]
    (F : SimulatorFamily Label) (H : TTy Label)
    (hsim : BoundedSimulation M t s B F H)
    (haccepts : ∃ x : BoundedTM.Input, M.Accepts x) :
    ∃ F' : SimulatorFamily (Section7Label Label),
      IsSection7Augmentation F H t B F' ∧
      F'.tileSet.card ≤ F.tileSet.card + 2 ∧
      ∀ x : BoundedTM.Input, M.Accepts x → 2 ≤ t x.length →
        ∃ N : ℕ, ∃ m : ℕ+,
        ∃ R : Representation 2 2 m
          (TTy (Section7Label Label))
          (TTy (FlippedL.Label.{u} N)),
          (m : ℕ) = 2 * B x.length ∧
          N + 1 = t x.length / 2 ∧
          ConstantOccupancyDecoder R (FlippedL.seedTile.{u} N) ∧
          SeedShapeMatches (F'.system x) N m R ∧
          EquivalentTerminalShapes (F'.system x) N m R :=
  Sec7.section7_reduction_core M t s B F H hsim haccepts

end MW17

end

section
universe u v w
open MW17 Tile Tile.ATAM Tile.Geometry Tile.Blocks in
theorem solution :
    ∀ {Q : Type w} [Inhabited Q] [DecidableEq Q]
    (M : BoundedTM.Machine Q) (t s B : ℕ → ℕ)
    {Label : Type v} [DecidableEq Label]
    (F : SimulatorFamily Label) (H : TTy Label)
    (hsim : BoundedSimulation M t s B F H)
    (haccepts : ∃ x : BoundedTM.Input, M.Accepts x),
    ∃ F' : SimulatorFamily (Section7Label Label),
      IsSection7Augmentation F H t B F' ∧
      F'.tileSet.card ≤ F.tileSet.card + 2 ∧
      ∀ x : BoundedTM.Input, M.Accepts x → 2 ≤ t x.length →
        ∃ N : ℕ, ∃ m : ℕ+,
        ∃ R : Representation 2 2 m
          (TTy (Section7Label Label))
          (TTy (FlippedL.Label.{u} N)),
          (m : ℕ) = 2 * B x.length ∧
          N + 1 = t x.length / 2 ∧
          ConstantOccupancyDecoder R (FlippedL.seedTile.{u} N) ∧
          SeedShapeMatches (F'.system x) N m R ∧
          EquivalentTerminalShapes (F'.system x) N m R :=
  @MW17.section7_shape_reduction_proof
end
