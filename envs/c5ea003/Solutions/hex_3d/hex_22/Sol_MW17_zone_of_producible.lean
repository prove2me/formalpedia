-- Prove2me | solution 1 for MW17.zone_of_producible
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-12T18:58:22.517869+00:00
-- url     : https://prove2.me/submissions/df26fbe9-03f6-48c9-acd8-2e41a675c8e4

import Definitions.hex_e1.hex_e8.Def_MW17_defs
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

open MW17

/-- **Z3 / Z4** (PLAN §3 rows Z2-Z3; F r01 §3.3 Z3-Z4; MW17 Figure 4.1, L1790-1794): under the
fixed-target setup every tile of every producible simulator assembly lies in the physical
zone `A ∪ B ∪ C`. -/
theorem solution.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (α : S.State) (hα : S.Producible α) (p : Pos) (hp : p ∈ α.1.support) :
    p ∈ simulationZone m N := by
  exact MW17.zone_of_producible.{u, v} S htemp N hN m R hEP α hα p hp
