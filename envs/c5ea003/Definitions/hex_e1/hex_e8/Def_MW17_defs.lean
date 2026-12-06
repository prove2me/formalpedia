-- Prove2me | Definitions.hex_e1.hex_e8.Def_MW17_defs
-- name    : MW17_defs
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-03T06:19:21.866191+00:00
-- url     : https://prove2.me/theorems/e1e8b8fe-85ef-4dfa-bdf6-5ec89e1b1fba
-- title:
--   Flipped-L systems $\mathcal T_N$ and the path vocabulary of Meunier and Woods (STOC 2017)
-- statement:
--   This module fixes the objects that Meunier and Woods add to the abstract Tile Assembly Model (aTAM) to prove that planar temperature-1 tile assembly is not intrinsically universal. The aTAM itself (systems, producible and terminal assemblies, $m$-block representations, clean mapping, equivalent productions, pointwise universality) is taken from the published definitions of the companion mission on Meunier et al. (SODA 2014); a tile type assigns to each of its four sides either no glue or one glue label.
--
--   1. **Flipped-L systems** (Definition 3.1). For $N\ge 0$, $\mathcal T_N=(T_N,\sigma_N,1)$ has glue labels $g_0,\dots,g_N,u$, all of strength $1$, and $N+3$ tile types: a seed tile with east glue $g_0$; arm tiles $h_k$ ($0\le k<N$) with west glue $g_k$ and east glue $g_{k+1}$; a corner tile with west glue $g_N$ and north glue $u$; a column tile with south and north glue $u$. The seed $\sigma_N$ is the seed tile alone at the origin. The flipped-L shape is
--   $$L_N=\{(x,0):0\le x\le N+1\}\cup\{(N+1,y):y\ge 0\}.$$
--   2. **Paths** (Definition 2.2). A path is a finite sequence $P=P_0P_1\cdots P_{n-1}$ of tiles $P_i=(\mathrm{pos}(P_i),\mathrm{type}(P_i))\in\mathbb Z^2\times T$ with pairwise distinct positions, in which each $P_{i+1}$ is adjacent to $P_i$ and binds to it with positive strength across their common side. A path **grows from** an assembly $\alpha$ if it is nonempty, its tiles are in the tile set, its positions are vacant in $\alpha$, and $P_0$ binds to a tile of $\alpha$; producible paths are the paths that grow from the seed.
--   3. **Conflict** (Section 2.3). Two paths conflict if they place different tile types at a common position; a path conflicts with an assembly $\alpha$ if at some position occupied by $\alpha$ it places a tile type different from the one of $\alpha$.
--   4. **$h$-successful paths** (Definition 5.7). For a scale factor $m\ge1$ let $h=10m$. A path is $h$-successful if it grows from the seed and its last tile is its only tile at height $y=h$; it is nowhere-$h$-successful if it has no tile at height $h$.
--   5. **Visible glues** (Definition 5.1). Let $\mathrm{mid}(P_i,P_{i+1})$ be the midpoint of the common side of $P_i$ and $P_{i+1}$. The glue $\mathrm{glue}(P_iP_{i+1})$ is visible (from the south) if $P_i$ and $P_{i+1}$ lie in the same row and no other midpoint $\mathrm{mid}(P_j,P_{j+1})$, $j\ne i$, lies on the closed downward vertical ray from $\mathrm{mid}(P_i,P_{i+1})$. It lies in $V_P^+$ (respectively $V_P^-$) if moreover $P_{i+1}$ is east (respectively west) of $P_i$. For a vertical line $\ell$, $P$'s visible glue on $\ell$ is a bond of $P$ with midpoint on $\ell$ such that no bond of $P$ has a lower midpoint on $\ell$.
--   6. **The line $\ell$ and Lemma 5.8 pairs**. For a system with $k$ tile types at scale $m$, $\ell$ is the vertical line $x=k(3m+1)+2m+\tfrac32$. For an $h$-successful path $P$, a side $s\in\{+,-\}$ with sign $\varepsilon=\pm1$, a pair of indices $i<j$ is a Lemma 5.8 pair if the index of $P$'s visible glue on $\ell$ is smaller than $i$, $\varepsilon(x(P_i)-\ell)>0$, $\varepsilon(x(P_j)-x(P_i))\ge 3m$, both $\mathrm{glue}(P_iP_{i+1})$ and $\mathrm{glue}(P_jP_{j+1})$ lie in $V_P^s$, the glues on the output sides of $P_i$ and $P_j$ are equal, and $|y(P_j)-y(P_i)|\le 3m$.
--   7. **Turns** (Section 2.3). Let $\rho(x,y)=(y,-x)$, $u=\mathrm{pos}(P_{i-1})-\mathrm{pos}(P_i)$ and $\tau=(\rho u,\rho^2u,\rho^3u)$. For $0<i$ with $\mathrm{pos}(P_{i+1})-\mathrm{pos}(P_i)$ in $\tau$, a tile $x$ is a right (respectively left) turn from $P$ at $i$ if $P_{0..i}x$ is a path and $\mathrm{pos}(x)-\mathrm{pos}(P_i)$ comes after (respectively before) $\mathrm{pos}(P_{i+1})-\mathrm{pos}(P_i)$ in $\tau$. A path $Q$ turns right (left) from $P$ if $Q$ begins with $P_{0..i}x$ for some right (left) turn $x$ from $P$ at $i$.
--   8. **Enclosing branches** (Definition 5.9). Let $P$ be $h$-successful and let $k$ be an index such that $P_{0..k}$ contains $P$'s visible glue on $\ell$ and $k+1<|P|$. A nonempty path $D$ of tiles of the tile set is an enclosing branch for $P$ at $k$ if $P_{0..k}D_{0..|D|-2}$ grows from the seed, $\mathrm{pos}(D_0)=\mathrm{pos}(P_{k+1})$, $P_k$ binds to $D_0$ and $\mathrm{glue}(P_kD_0)$ is visible relative to $P_{0..k}D_{0..|D|-2}$, the sequence $P_{0..k}D$ never steps back to the position it occupied two steps earlier, and either (1) $\mathrm{pos}(D_{|D|-1})$ is occupied by the seed or by $P_{0..k}$, or (2) $\mathrm{mid}(D_{|D|-2},D_{|D|-1})$ lies on $\ell$ strictly below every bond midpoint of $P$ on $\ell$.
--   9. **Simulation zone** (Figure 4.1). For $\mathcal T_N$ at scale $m$,
--   $$Z_{m,N}=A\cup B\cup C,\quad A=[0,(N+2)m-1]\times[-m,2m-1],\quad B=[-m,-1]\times[0,m-1],\quad C=[Nm,(N+3)m-1]\times[0,\infty)$$
--
--   These are the objects of every statement in the mission: $\mathcal T_N$ are the targets that no planar temperature-1 tile set can simulate for all $N$, and the path notions carry the pumping and blocking arguments of Sections 5 and 6.
--
--   **Formalization Note** Bond midpoints have half-integer coordinates and are stored doubled. The printed line $\ell$ is $x=k(3m+1)+m+1.5$; it is moved $m$ to the right because equivalent productions only confine the simulator seed to the origin block and its four neighbours. Visible glues are restricted to horizontal bonds, producible paths are anchored growth from the seed, and Lemma 5.8 pairs carry the corrected conditions (the pair follows $P$'s visible glue on $\ell$; vertical distance at most $3m$). The inventory and non-backtracking clauses of enclosing branches are implied by Definition 5.9 except for a two-tile branch ending at $\mathrm{pos}(P_k)$, which they exclude so that the turns of Lemma 5.10 have a forward reference direction.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, Definition 2.2 (p. 9, mw17.txt lines 409-462), turns (p. 11, lines 545-566), Definition 3.1 (p. 14, lines 698-726), Figure 4.1 (p. 15, lines 767-786), Definition 5.1 (pp. 16-17, lines 833-866), Definition 5.7 (p. 23, lines 1173-1189), Lemma 5.8 conditions (p. 23, lines 1196-1206), Definition 5.9 (p. 24, lines 1245-1252); statement plan nodes W1, PATH1-2, PATH5, H1, VIS0, B0, REP, Z2, ORD1 with repairs E2, E4, SEED, REP, ENDPT/EC

import Definitions.hex_70.hex_d2.Def_Tile_Simulation_IntrinsicUniversality_r3
import Definitions.hex_ce.hex_9b.Def_Tile_ATAM_SingletonRoot_r3

/-!
# Meunier and Woods (STOC 2017): the flipped-L witness and the path vocabulary

Source: P.-É. Meunier and D. Woods, "The non-cooperative tile assembly model is not
intrinsically universal or capable of bounded Turing machine simulation", STOC 2017,
arXiv:1702.00353.  `Lnnn` are line numbers of the text extraction `cold-1026/mw17.txt`.
Repairs of printed statements follow the signed plan `tile-plan-conj14/plans/conj14/PLAN.md`
§2 (labels E2, E4, E5, SEED, ENDPT/EC, REP); each use is marked "(repair X)".

The tile assembly model, simulation and intrinsic universality are the published private
definitions `Tile_*_r3` of the Theorem 1.3 mission (paper 1's formal language): `System`,
`EquivalentProductions`, `Representation`, `MapsCleanly`, `PointwiseUniversalAt`.  This file
adds only what MW17 itself defines: the flipped-L systems `T_N` (Definition 3.1), paths and
producible paths (Definition 2.2, L413-462), h-successful paths (Definition 5.7), visible
glues (Definition 5.1), turns (L551-560), the line `ℓ` and the six properties of Lemma 5.8,
enclosing branches (Definition 5.9), conflict (L452-455) and the simulation zone (Fig. 4.1).

Coordinates: `p : Fin 2 → ℤ`, `p 0` is `x`, `p 1` is `y`.  Glue midpoints have
half-integer coordinates and are stored doubled: `mid(A, B)` is the integer vector `A + B`;
a vertical line at abscissa `c + 1/2` is stored as `2c + 1`.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u

/-! ## 1. Carriers and sides -/

/-- A point of `ℤ²`; coordinate `0` is `x`, coordinate `1` is `y`. -/
abbrev Pos := Geometry.Position 2

/-- A tile `((x, y), t) ∈ ℤ² × T` (L322, L409-410) of a planar system with glue labels `Label`. -/
abbrev PTile (Label : Type*) := Pos × TileType 2 (GluePort Label)

/-- East side (positive `x`). -/
def east : Direction 2 := ⟨0, .positive⟩
/-- West side. -/
def west : Direction 2 := ⟨0, .negative⟩
/-- North side (positive `y`). -/
def north : Direction 2 := ⟨1, .positive⟩
/-- South side. -/
def south : Direction 2 := ⟨1, .negative⟩

/-- The tile type with north, east, south and west glues `n, e, s, w` (L319-321). -/
def mkTile {Label : Type*} (n e s w : GluePort Label) : TileType 2 (GluePort Label) :=
  fun dir => if dir.axis = 0 then (if dir.sign = .positive then e else w)
    else (if dir.sign = .positive then n else s)

/-! ## 2. The flipped-L systems `T_N` (Definition 3.1, Figure 3.1, L698-726) -/

namespace FlippedL

/-- Glue labels of `T_N`: `g_0, ..., g_N` on the horizontal arm and `u = N + 1` on the
vertical arm, lifted to universe `u` so that `T_N` is a target of any universe. -/
abbrev Label (N : ℕ) : Type u := ULift.{u} (Fin (N + 2))

/-- The glue `g_k` (`k ≤ N`), and `u` for `k = N + 1`. -/
def glue (N k : ℕ) : Label.{u} N := ULift.up ⟨k % (N + 2), Nat.mod_lt _ (by omega)⟩

/-- The seed tile: east glue `g_0`, other sides blank. -/
def seedTile (N : ℕ) : TileType 2 (GluePort (Label.{u} N)) :=
  mkTile none (some (glue N 0)) none none

/-- The arm tile `h_k`: west glue `g_k`, east glue `g_{k+1}` (`k < N`). -/
def armTile (N k : ℕ) : TileType 2 (GluePort (Label.{u} N)) :=
  mkTile none (some (glue N (k + 1))) none (some (glue N k))

/-- The corner tile: west glue `g_N`, north glue `u`. -/
def cornerTile (N : ℕ) : TileType 2 (GluePort (Label.{u} N)) :=
  mkTile (some (glue N (N + 1))) none none (some (glue N N))

/-- The vertical tile: south and north glue `u`. -/
def columnTile (N : ℕ) : TileType 2 (GluePort (Label.{u} N)) :=
  mkTile (some (glue N (N + 1))) none (some (glue N (N + 1))) none

/-- The `N + 3` tile types of `T_N`. -/
def tileSet (N : ℕ) : Finset (TileType 2 (GluePort (Label.{u} N))) :=
  insert (seedTile N) (insert (cornerTile N) (insert (columnTile N)
    ((Finset.range N).image (armTile N))))

/-- The seed `σ_N`: the seed tile alone at the origin. -/
def seed (N : ℕ) : RawAssembly 2 (GluePort (Label.{u} N)) :=
  System.SingletonRoot.raw Position.origin (seedTile N)

/-- `T_N = (T_N, σ_N, 1)` (Definition 3.1): all glues have strength 1, temperature 1.  It
grows `N + 1` steps east from the seed and then infinitely north (Figure 3.1). -/
def system (N : ℕ) : System 2 (Label.{u} N) where
  glue := ⟨fun _ => 1⟩
  tileSet := tileSet N
  seed := seed N
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by
    rw [seed, System.SingletonRoot.raw_support]
    exact Set.finite_singleton _
  seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
  seed_usesOnly := by
    intro p t hp
    by_cases hpo : p = Position.origin
    · subst hpo
      rw [seed, System.SingletonRoot.raw_root] at hp
      cases hp
      simp [tileSet]
    · rw [seed, System.SingletonRoot.raw_of_ne _ hpo] at hp
      cases hp
  seed_stable := stable_one_of_bindingConnected
    (System.SingletonRoot.raw_bindingConnected _ _ _)

/-- The flipped-L shape `L_N = {(x, 0) : 0 ≤ x ≤ N+1} ∪ {(N+1, y) : y ≥ 0}` (Figure 3.1),
the support of the unique terminal assembly of `T_N`. -/
def shape (N : ℕ) : Set Pos :=
  {p | (p 1 = 0 ∧ 0 ≤ p 0 ∧ p 0 ≤ (N : ℤ) + 1) ∨ (p 0 = (N : ℤ) + 1 ∧ 0 ≤ p 1)}

end FlippedL

/-! ## 3. Paths (Definition 2.2, L413-462) -/

variable {Label : Type*} [DecidableEq Label]

/-- The `i`-th tile `P_i` of a finite path.  Every use below carries an explicit index
bound, so the default value is never consulted on a guarded use. -/
def tl (P : List (PTile Label)) (i : ℕ) : PTile Label := P.getD i default

/-- `pos(P_i)`. -/
def ps (P : List (PTile Label)) (i : ℕ) : Pos := (tl P i).1

/-- `type(P_i)`. -/
def ty (P : List (PTile Label)) (i : ℕ) : TileType 2 (GluePort Label) := (tl P i).2

/-- `a` and `b` interact (L325-327): `b` is adjacent to `a` and their abutting glues bind
with positive strength in `S` (the published `PositiveRouteStep` from parent `a` to child `b`). -/
def Interacts (S : System 2 Label) (a b : PTile Label) : Prop :=
  PositiveRouteStep S.glue.interactionLaw a b

/-- Definition 2.2, finite case: consecutive tiles interact, positions pairwise distinct. -/
def IsPath (S : System 2 Label) (P : List (PTile Label)) : Prop :=
  (∀ i, i + 1 < P.length → Interacts S (tl P i) (tl P (i + 1))) ∧
    ∀ i j, i < P.length → j < P.length → ps P i = ps P j → i = j

/-- Anchored growth (plan PATH2 = F2, repair E4: producible paths as chronological growth,
L446-449 with footnote 6, L460-462).  `GrowsFrom α P`: `P` is a nonempty path, every position
of `P` is vacant in `α`, `P_0` bonds to a tile of `α`, and every tile of `P` is in the
inventory. -/
def GrowsFrom (S : System 2 Label) (α : S.State) (P : List (PTile Label)) : Prop :=
  IsPath S P ∧ P ≠ [] ∧ (∀ a ∈ P, α.1 a.1 = none) ∧
    (∃ q t, α.1 q = some t ∧ Interacts S (q, t) (tl P 0)) ∧
    ∀ a ∈ P, a.2 ∈ S.tileSet

/-- Two paths conflict (L452-455): different tile types at a common position. -/
def PathsConflict (P Q : List (PTile Label)) : Prop :=
  ∃ a ∈ P, ∃ b ∈ Q, a.1 = b.1 ∧ a.2 ≠ b.2

/-- A path conflicts with an assembly (L452-455). -/
def ConflictsWith (P : List (PTile Label)) (α : RawAssembly 2 (GluePort Label)) : Prop :=
  ∃ a ∈ P, ∃ t, α a.1 = some t ∧ t ≠ a.2

/-! ## 4. h-successful paths (Definition 5.7, L1173-1189) -/

/-- The height `h = 10m` (L1174-1175). -/
def hHeight (m : ℕ+) : ℤ := 10 * (m : ℤ)

/-- `P ∈ PU` (Definition 5.7; plan H1): a path growing from the seed with exactly one tile at
height `h`, its last tile. -/
def HSuccessful (S : System 2 Label) (m : ℕ+) (P : List (PTile Label)) : Prop :=
  GrowsFrom S S.seedState P ∧
    ∀ i, i < P.length → (ps P i 1 = hHeight m ↔ i + 1 = P.length)

/-- A nowhere-h-successful path has no tile at height `h` (L1187-1188). -/
def NowhereHSuccessful (m : ℕ+) (P : List (PTile Label)) : Prop :=
  ∀ a ∈ P, a.1 1 ≠ hHeight m

/-! ## 5. Visible glues (Definition 5.1, L833-866) -/

/-- `glue(P_i P_{i+1})` exists. -/
def HasGlue (P : List (PTile Label)) (i : ℕ) : Prop := i + 1 < P.length

/-- `2 · mid(P_i, P_{i+1})`. -/
def mid2 (P : List (PTile Label)) (i : ℕ) : Pos := ps P i + ps P (i + 1)

/-- The output side of `P_i` points in direction `e`. -/
def OutputDir (P : List (PTile Label)) (i : ℕ) (e : Direction 2) : Prop :=
  HasGlue P i ∧ ps P (i + 1) = Position.translate e.step (ps P i)

/-- Definition 5.1 restricted to horizontal bonds (repair E2): `glue(P_i P_{i+1})` is a
horizontal glue and the southward vertical ray from `mid(P_i, P_{i+1})` contains no
`mid(P_j, P_{j+1})`, `j ≠ i`.  The seed is not an obstacle (Def. 5.1 mentions only `P`). -/
def Visible (P : List (PTile Label)) (i : ℕ) : Prop :=
  HasGlue P i ∧ ps P (i + 1) 1 = ps P i 1 ∧
    ∀ j, HasGlue P j → j ≠ i → ¬ (mid2 P j 0 = mid2 P i 0 ∧ mid2 P j 1 ≤ mid2 P i 1)

/-- The two polarities: `plus` for `V⁺_P` (east output sides), `minus` for `V⁻_P` (west). -/
inductive Side where
  | plus
  | minus
  deriving DecidableEq

/-- The output direction of a polarity. -/
def Side.dir : Side → Direction 2
  | .plus => east
  | .minus => west

/-- `glue(P_i P_{i+1}) ∈ V⁺_P` (resp. `V⁻_P`) (L841-843). -/
def VSide (P : List (PTile Label)) (s : Side) (i : ℕ) : Prop :=
  Visible P i ∧ OutputDir P i s.dir

/-- "`P`'s visible glue on `l`" (L845-851), `l` the vertical line of doubled abscissa `x2`:
a glue with midpoint on `l` such that no other glue midpoint on `l` is lower. -/
def VisibleGlueOn (P : List (PTile Label)) (x2 : ℤ) (i : ℕ) : Prop :=
  HasGlue P i ∧ mid2 P i 0 = x2 ∧
    ∀ j, HasGlue P j → j ≠ i → mid2 P j 0 = x2 → ¬ (mid2 P j 1 < mid2 P i 1)

/-- Doubled abscissa of `ℓ`.  Printed: `x = |U|(3m+1) + m + 1.5` (L1196-1197); repair SEED
(seed in the five-block cross, plan §4): `x = |U|(3m+1) + 2m + 3/2`. -/
def ell2 (S : System 2 Label) (m : ℕ+) : ℤ :=
  2 * ((S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 2 * (m : ℤ)) + 3

/-- The hypothesis of Lemma 5.8: `P`'s visible glue on `ℓ` is in `V^s_P`. -/
def VisibleOnEllIn (S : System 2 Label) (m : ℕ+) (P : List (PTile Label)) (s : Side) :
    Prop :=
  ∃ v, VisibleGlueOn P (ell2 S m) v ∧ OutputDir P v s.dir

/-- Equal glue types (L563-566): the glue on the output side of `P_i` equals the glue on
the output side of `P_j`. -/
def SameGlueType (P : List (PTile Label)) (i j : ℕ) : Prop :=
  ∃ e f : Direction 2, OutputDir P i e ∧ OutputDir P j f ∧ ty P i e = ty P j f

/-- The conclusions of Lemma 5.8 (L1196-1206) in the repaired form REP (plan §3): indices
`v < i < j` with `v` the visible glue on `ℓ`; with `ε = +1` for `plus`, `-1` for `minus`:
`ε(x(P_i) - ℓ) > 0` (1), `ε(x(P_j) - x(P_i)) ≥ 3m` (2-3), both glues in `V^s_P` (4), same
glue type (5), `|y(P_j) - y(P_i)| ≤ 3m` (6). -/
def Lemma58Pair (S : System 2 Label) (m : ℕ+) (P : List (PTile Label)) (s : Side)
    (i j : ℕ) : Prop :=
  i < j ∧ HasGlue P j ∧
    (∀ v, VisibleGlueOn P (ell2 S m) v → v < i) ∧
    (match s with
      | .plus => ell2 S m < 2 * ps P i 0 ∧ 3 * (m : ℤ) ≤ ps P j 0 - ps P i 0
      | .minus => 2 * ps P i 0 < ell2 S m ∧ 3 * (m : ℤ) ≤ ps P i 0 - ps P j 0) ∧
    VSide P s i ∧ VSide P s j ∧ SameGlueType P i j ∧
    |ps P j 1 - ps P i 1| ≤ 3 * (m : ℤ)

/-! ## 6. Turns (L551-560) -/

/-- `ρ = (0 1; -1 0)` on column vectors, `ρ (x, y) = (y, -x)`: a clockwise quarter turn. -/
def rho (v : Pos) : Pos := ![v 1, -v 0]

/-- Index of `w` in `τ = (ρu, ρ²u, ρ³u)` (`1, 2, 3`), `0` if absent. -/
def tauIndex (u w : Pos) : ℕ :=
  open Classical in
  if w = rho u then 1 else if w = rho (rho u) then 2
    else if w = rho (rho (rho u)) then 3 else 0

/-- `P_{0..i} x` is a right turn from `P` at `i` (L545-554): with `u = pos(P_{i-1}) - pos(P_i)`,
`pos(P_{i+1}) - pos(P_i)` appears in `τ` and `pos(x) - pos(P_i)` appears after it in `τ`.  ("Appears
after `P_i P_{i+1}` in `τ`", L554, presupposes that `P_i P_{i+1}` appears in `τ`; this makes the right
and left turn predicates mirror images.) -/
def RightTurnAt (S : System 2 Label) (P : List (PTile Label)) (i : ℕ) (x : PTile Label) :
    Prop :=
  0 < i ∧ i + 1 < P.length ∧ IsPath S (P.take (i + 1) ++ [x]) ∧
    0 < tauIndex (ps P (i - 1) - ps P i) (ps P (i + 1) - ps P i) ∧
    tauIndex (ps P (i - 1) - ps P i) (ps P (i + 1) - ps P i) <
      tauIndex (ps P (i - 1) - ps P i) (x.1 - ps P i)

/-- Left turn (L545-554): `pos(x) - pos(P_i)` appears in `τ` before `pos(P_{i+1}) - pos(P_i)`. -/
def LeftTurnAt (S : System 2 Label) (P : List (PTile Label)) (i : ℕ) (x : PTile Label) :
    Prop :=
  0 < i ∧ i + 1 < P.length ∧ IsPath S (P.take (i + 1) ++ [x]) ∧
    0 < tauIndex (ps P (i - 1) - ps P i) (x.1 - ps P i) ∧
    tauIndex (ps P (i - 1) - ps P i) (x.1 - ps P i) <
      tauIndex (ps P (i - 1) - ps P i) (ps P (i + 1) - ps P i)

/-- `Q` turns right (`plus`) or left (`minus`) from the reference `P`: for some `i`, `Q` has
the prefix `P_{0..i} x` with `x` a right (left) turn from `P` at `i`. -/
def TurnsFrom (S : System 2 Label) (s : Side) (Q P : List (PTile Label)) : Prop :=
  ∃ i, i + 1 < Q.length ∧ Q.take (i + 1) = P.take (i + 1) ∧
    match s with
    | .plus => RightTurnAt S P i (tl Q (i + 1))
    | .minus => LeftTurnAt S P i (tl Q (i + 1))

/-! ## 7. Enclosing branches (Definition 5.9, L1245-1256) -/

/-- Definition 5.9: `D` is an enclosing branch for `P ∈ PU` at `k`.  `P_{0..k}` contains `P`'s
visible glue on `ℓ`; `D` is a path; `P_{0..k} D_{0..|D|-2}` grows from the seed (plan B0); `pos(D_0) = pos(P_{k+1})`;
`P_k` interacts with `D_0` (then `glue(P_k D_0) = glue(P_k P_{k+1})`: same side of `P_k`, same
index); that glue is visible relative to `P_{0..k} D_{0..|D|-2}`; and (1) `pos(D_{|D|-1})` lies in
`dom σ ∪ pos(P_{0..k})`, or (2) `mid(D_{|D|-2}, D_{|D|-1})` is on `ℓ` strictly below every point
of `E_P ∩ ℓ`, i.e. below every glue midpoint of `P` on `ℓ` (`ℓ` has half-integer abscissa).

Two further clauses (cold audit FABLE-AUDIT-1 §2.7): every tile of `D` is an inventory tile (MW17
paths consist of tiles `((x, y), t) ∈ ℤ² × T`, L413-414); and the grown reference `P_{0..k} D` never
steps back onto the position two steps earlier.  For `|D| ≥ 3` the second clause follows from `D` and
`P_{0..k} D_{0..|D|-2}` being paths (Def 5.9, L1248-1249); it excludes only `|D| = 2` with
`pos(D_1) = pos(P_k)`.  The turn of Lemma 5.10(ii) (L545-554) measured against this reference needs
a forward direction there, as in plan PLAN §7.10 `Geometry/Planar/Turn` ("nonbacktracking
alternatives") and row EC ("departs ε-wards of the excluded next tile"). -/
def EnclosingBranch (S : System 2 Label) (m : ℕ+) (P : List (PTile Label)) (k : ℕ)
    (D : List (PTile Label)) : Prop :=
  HSuccessful S m P ∧
    (∃ v, VisibleGlueOn P (ell2 S m) v ∧ v + 1 ≤ k) ∧
    k + 1 < P.length ∧ D ≠ [] ∧ IsPath S D ∧ (∀ a ∈ D, a.2 ∈ S.tileSet) ∧
    (∀ t, t + 2 < (P.take (k + 1) ++ D).length →
      ps (P.take (k + 1) ++ D) (t + 2) ≠ ps (P.take (k + 1) ++ D) t) ∧
    GrowsFrom S S.seedState (P.take (k + 1) ++ D.dropLast) ∧
    ps D 0 = ps P (k + 1) ∧
    Interacts S (tl P k) (tl D 0) ∧
    Visible (P.take (k + 1) ++ D.dropLast) k ∧
    ((S.seed (ps D (D.length - 1)) ≠ none ∨
        ∃ a ∈ P.take (k + 1), a.1 = ps D (D.length - 1)) ∨
      (2 ≤ D.length ∧ mid2 D (D.length - 2) 0 = ell2 S m ∧
        ∀ j, HasGlue P j → mid2 P j 0 = ell2 S m → mid2 D (D.length - 2) 1 < mid2 P j 1))

/-- `Q` has the same visible glue on `ℓ` as `P` (Lemma 5.10(2)(i)): the glue at one index is
the visible glue on `ℓ` of both. -/
def SameVisibleGlueOnEll (S : System 2 Label) (m : ℕ+) (Q P : List (PTile Label)) : Prop :=
  ∃ v, VisibleGlueOn P (ell2 S m) v ∧ VisibleGlueOn Q (ell2 S m) v

/-- "`Q` has a lower visible glue on `ℓ` than `P`" (Lemma 5.10(2)(ii); F r01 B1(ii): the
candidate `Q` has a visible glue on `ℓ` with smaller row than `P`'s). -/
def LowerVisibleGlueOnEll (S : System 2 Label) (m : ℕ+) (Q P : List (PTile Label)) : Prop :=
  ∃ r, VisibleGlueOn Q (ell2 S m) r ∧
    ∀ v, VisibleGlueOn P (ell2 S m) v → mid2 Q r 1 < mid2 P v 1

/-! ## 8. Simulation zone (Figure 4.1, L767-786; plan Z2, F r01 Z3) -/

/-- The physical simulation zone `A ∪ B ∪ C` for `T_N` at scale `m` (plan §4 and Z2):
`A = [0,(N+2)m-1] × [-m,2m-1]`, `B = [-m,-1] × [0,m-1]`, `C = [Nm,(N+3)m-1] × [0,∞)`. -/
def simulationZone (m : ℕ+) (N : ℕ) : Set Pos :=
  {p | (0 ≤ p 0 ∧ p 0 ≤ ((N : ℤ) + 2) * m - 1 ∧ -(m : ℤ) ≤ p 1 ∧ p 1 ≤ 2 * (m : ℤ) - 1) ∨
    (-(m : ℤ) ≤ p 0 ∧ p 0 ≤ -1 ∧ 0 ≤ p 1 ∧ p 1 ≤ (m : ℤ) - 1) ∨
    ((N : ℤ) * m ≤ p 0 ∧ p 0 ≤ ((N : ℤ) + 3) * m - 1 ∧ 0 ≤ p 1)}

end MW17


