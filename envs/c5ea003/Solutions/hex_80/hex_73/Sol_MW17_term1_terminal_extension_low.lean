-- Prove2me | solution 1 for MW17.term1_terminal_extension_low
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-03T22:39:10.486088+00:00
-- url     : https://prove2.me/submissions/3a7db875-033d-4660-b6cc-f267f5006d84

import Definitions.hex_e1.hex_e8.Def_MW17_defs
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-! Self-contained solution for `MW17.term1_terminal_extension_low`: helper modules TNPrefix, NLarge, M2Core, M2, ActivationRecord, Alive, Term inlined from ~/repos/p2m mw17-p2m/lemmas (commits 56f44f3, 2384ca9). -/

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

open MW17

theorem solution.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (α : S.State) (hα : S.Producible α)
    (hlow : ∀ p ∈ α.1.support, p 1 ≠ hHeight m)
    (hblock : ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1) :
    ∃ β : S.State, S.Producible β ∧ S.Terminal β ∧
      Tile.Configuration.IsSubconfiguration α.1 β.1 ∧ ∀ p ∈ β.1.support, p 1 < hHeight m :=
  MW17.Proofs.term1_terminal_extension_low S htemp N hN m R hEP α hα hlow hblock
