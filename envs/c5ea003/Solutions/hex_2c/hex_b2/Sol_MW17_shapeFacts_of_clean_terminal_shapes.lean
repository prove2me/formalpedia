-- Prove2me | solution 1 for MW17.shapeFacts_of_clean_terminal_shapes
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-21T22:30:03.364277+00:00
-- url     : https://prove2.me/submissions/8b6bcf7b-52ed-4fe2-9091-24c4d7d0fafb

import Definitions.hex_6a.hex_1e.Def_MW17_shape
import Definitions.hex_e1.hex_e8.Def_MW17_defs
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Definitions.hex_be.hex_0a.Def_Tile_Geometry_Grid_r3
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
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
import Mathlib.Data.Int.Interval
import Definitions.hex_5c.hex_17.Def_Tile_ATAM_FiniteRun_r3
import Definitions.hex_d7.hex_6e.Def_Tile_ATAM_Ancestry_r3
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Pigeonhole
import Theorems.hex_07.hex_19.Thm_MW17_emptyUndefined_of_seedShape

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

/- lemmas.M2 -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

theorem vec2_one (a b : ℤ) : (![a, b] : Pos) 1 = b := rfl

section Lists

variable {α : Type*}

end Lists

section Routes

variable {Label : Type v} [DecidableEq Label] {law : Model.InteractionLaw (GluePort Label)}

end Routes

section Entry

variable {Label : Type v} [DecidableEq Label] {S : System 2 Label} {N : ℕ}
  {R : Representation 2 2 2 (TileType 2 (GluePort Label))
    (TileType 2 (GluePort (FlippedL.Label.{u} N)))}
  (hcore : Simulation.ProductionCore R (SliceEmbedding.sameDimension 2) S
    (FlippedL.system.{u} N))

include hcore

end Entry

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

/- lemmas.Z3Zone -/

section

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

end MW17

end

/- Thm_MW17_shape -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

/-- Reading B adapter: terminal-support equality, represented-seed equality,
seed cleanliness, and terminal cleanliness derive exactly Z, Seed, and T.
Adjacent fuzz remains permitted. -/
theorem shapeFacts_of_clean_terminal_shapes_proof
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hshapes : EquivalentTerminalShapes S N m R)
    (hseed : SeedShapeMatches S N m R)
    (hseedClean : R.MapsCleanly (SliceEmbedding.sameDimension 2) S.seed)
    (hterminalClean : ∀ a : S.State,
      S.Producible a → S.Terminal a →
        R.MapsCleanly (SliceEmbedding.sameDimension 2) a.1) :
    ShapeFacts S N m := by
  classical
  have hempty := emptyUndefined_of_seedShape S N m R hseed
  have hms : (0 : ℤ) < ((m : ℕ) : ℤ) := by exact_mod_cast m.pos
  refine ⟨?_, ?_, ?_⟩
  · -- Z
    intro a ha p hp
    obtain ⟨β, hαβ, hterm⟩ := S.exists_terminalExtension a
    have hβ : S.Producible β := System.Produces.trans S ha hαβ
    have hsub : Configuration.IsSubconfiguration a.1 β.1 :=
      System.Produces.isSubconfiguration S hαβ
    have hpβ : p ∈ β.1.support := hsub.support_mono hp
    have hocc : OccupiedBlock m β.1 (blockIndex m p) :=
      (occupiedBlock_iff_exists_physical β.1 (blockIndex m p)).2
        ⟨p, (mem_cells_iff m (blockIndex m p) p).2 rfl, hpβ⟩
    apply Z3.zone_of_block m N p
    change Z3.BlockOK N (blockIndex m p)
    have hmem : (R.represented (SliceEmbedding.sameDimension 2) β.1).support ∈
        RepresentedTerminalShapes S N m R := ⟨β, hβ, hterm, rfl⟩
    rw [hshapes] at hmem
    obtain ⟨b, hb, -, hbsupp⟩ := hmem
    rcases hterminalClean β hβ hterm with horigin | hreg
    · rw [horigin _ hocc]
      have h0 : (Geometry.Position.origin : Pos) 0 = 0 := rfl
      have h1 : (Geometry.Position.origin : Pos) 1 = 0 := rfl
      unfold Z3.BlockOK
      omega
    · obtain ⟨q, hqsupp, hnear⟩ := hreg _ hocc
      rw [← hbsupp] at hqsupp
      have hτq : b.1 q ≠ none := hqsupp
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hτq
      obtain ⟨n, hn, -, -⟩ := FlippedL.tinv_of_producible N hb q t ht
      have hqL : (q 1 = 0 ∧ 0 ≤ q 0 ∧ q 0 ≤ (N : ℤ) + 1) ∨
          (q 0 = (N : ℤ) + 1 ∧ 0 ≤ q 1) := by
        rw [hn]
        rcases FlippedL.lpos_coords N n with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> omega
      exact Z3.blockOK_of_near N _ q hqL hnear
  · -- Seed cage
    intro p hp
    have hpn : S.seed p ≠ none := hp
    have hocc : OccupiedBlock m S.seed (blockIndex m p) :=
      (occupiedBlock_iff_exists_physical S.seed (blockIndex m p)).2
        ⟨p, (mem_cells_iff m (blockIndex m p) p).2 rfl, hp⟩
    obtain ⟨l0, u0⟩ := Z3.cell_lo_hi ((m : ℕ) : ℤ) (p 0) hms
    obtain ⟨l1, u1⟩ := Z3.cell_lo_hi ((m : ℕ) : ℤ) (p 1) hms
    have key : (-1 ≤ p 0 / ((m : ℕ) : ℤ) ∧ p 0 / ((m : ℕ) : ℤ) ≤ 1 ∧
        -1 ≤ p 1 / ((m : ℕ) : ℤ) ∧ p 1 / ((m : ℕ) : ℤ) ≤ 1) →
        -(m : ℤ) ≤ p 0 ∧ p 0 < 2 * (m : ℤ) ∧ -(m : ℤ) ≤ p 1 ∧ p 1 < 2 * (m : ℤ) := by
      intro ⟨h1, h2, h3, h4⟩
      generalize p 0 / ((m : ℕ) : ℤ) = b0 at h1 h2 l0 u0
      generalize p 1 / ((m : ℕ) : ℤ) = b1 at h3 h4 l1 u1
      have k1 := mul_le_mul_of_nonneg_left h1 hms.le
      have k2 := mul_le_mul_of_nonneg_left h2 hms.le
      have k3 := mul_le_mul_of_nonneg_left h3 hms.le
      have k4 := mul_le_mul_of_nonneg_left h4 hms.le
      have e : ((m : ℕ+) : ℤ) = ((m : ℕ) : ℤ) := rfl
      rw [e]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
    apply key
    have e0 : blockIndex m p 0 = p 0 / ((m : ℕ) : ℤ) := rfl
    have e1 : blockIndex m p 1 = p 1 / ((m : ℕ) : ℤ) := rfl
    rcases hseedClean with horigin | hreg
    · have hb := horigin _ hocc
      have h0 : p 0 / ((m : ℕ) : ℤ) = 0 := congrFun hb 0
      have h1 : p 1 / ((m : ℕ) : ℤ) = 0 := congrFun hb 1
      omega
    · obtain ⟨q, hqsupp, hnear⟩ := hreg _ hocc
      rw [hseed] at hqsupp
      have hq0 : q = Geometry.Position.origin := by
        by_contra hne
        apply hqsupp
        rw [FlippedL.seed, System.SingletonRoot.raw_of_ne _ hne]
      subst hq0
      rcases hnear with he | ⟨e, he⟩
      · have h0 := congrFun he 0
        have h1 := congrFun he 1
        have o0 : (Geometry.Position.origin : Pos) 0 = 0 := rfl
        have o1 : (Geometry.Position.origin : Pos) 1 = 0 := rfl
        simp only [SliceEmbedding.sameDimension_embed] at h0 h1
        omega
      · have h0 := congrFun he 0
        have h1 := congrFun he 1
        have o0 : (Geometry.Position.origin : Pos) 0 = 0 := rfl
        have o1 : (Geometry.Position.origin : Pos) 1 = 0 := rfl
        simp only [SliceEmbedding.sameDimension_embed, Position.translate_apply] at h0 h1
        rcases dir_cases e with rfl | rfl | rfl | rfl <;>
          simp only [east_step_zero, east_step_one, west_step_zero, west_step_one,
            north_step_zero, north_step_one, south_step_zero, south_step_one] at h0 h1 <;> omega
  · -- T
    intro a ha hterm
    have hmem : (R.represented (SliceEmbedding.sameDimension 2) a.1).support ∈
        RepresentedTerminalShapes S N m R := ⟨a, ha, hterm, rfl⟩
    rw [hshapes] at hmem
    obtain ⟨b, hb, hbterm, hbsupp⟩ := hmem
    have hfull := FlippedL.terminal_full_all N hb hbterm (N + 11)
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
    have hmemsupp : (![(N : ℤ) + 1, 10] : Pos) ∈
        (R.represented (SliceEmbedding.sameDimension 2) a.1).support := by
      rw [← hbsupp, ← hq]
      exact hfull
    have hdec : R.decode (extract m a.1 ![(N : ℤ) + 1, 10]) ≠ none := hmemsupp
    by_contra h
    rw [extract_eq_empty_of_not_occupiedBlock
      (show ¬ OccupiedBlock m a.1 ![(N : ℤ) + 1, 10] from h), hempty] at hdec
    exact hdec rfl

end MW17

end

section
universe u v
open MW17 Tile Tile.ATAM Tile.Geometry Tile.Blocks in
theorem solution :
    ∀ {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hshapes : EquivalentTerminalShapes S N m R)
    (hseed : SeedShapeMatches S N m R)
    (hseedClean : R.MapsCleanly (SliceEmbedding.sameDimension 2) S.seed)
    (hterminalClean : ∀ a : S.State,
      S.Producible a → S.Terminal a →
        R.MapsCleanly (SliceEmbedding.sameDimension 2) a.1),
    ShapeFacts S N m :=
  @MW17.shapeFacts_of_clean_terminal_shapes_proof
end
