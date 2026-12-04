-- Prove2me | solution 1 for ContinuousRectangleTilings.BarCocycle.horizontal_rows_conjugate_powers
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:34:53.081485+00:00
-- url     : https://prove2.me/submissions/eebef688-25a9-4cf4-9518-1d6c8e3f7f99

import Mathlib.Tactic.Group
import Mathlib.Data.Int.Init
import Init
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.GroupTheory.CoprodI
import Mathlib.Data.Fintype.Pigeonhole
import Definitions.hex_19.hex_11.Def_RectangleTilingsBarPotential
import Definitions.hex_f9.hex_eb.Def_RectangleTilingsPeriodicBarRow
import Definitions.hex_f7.hex_41.Def_RectangleTilingsGridCocycle
import Definitions.hex_f6.hex_2d.Def_RectangleTilingsRowComparison
import Definitions.hex_af.hex_94.Def_RectangleTilingsBarGroup
import Definitions.hex_c3.hex_0a.Def_RectangleTilingsBarCocycle
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

set_option autoImplicit false

namespace ContinuousRectangleTilings

variable {G : Type*} [Group G]





private theorem lineProduct_step (edge : ℤ → G) (n : ℤ) :
    lineProduct edge (n + 1) = lineProduct edge n * edge n := by
  by_cases hn : 0 ≤ n
  · exact Int.inductionOn'_add_one hn
  · have h : n + 1 ≤ 0 := by omega
    have hb : lineProduct edge (n + 1 - 1) =
        lineProduct edge (n + 1) * (edge (n + 1 - 1))⁻¹ :=
      Int.inductionOn'_sub_one h
    rw [show n + 1 - 1 = n by omega] at hb
    rw [hb]
    group

private theorem lineRecurrence_unique {edge F F' : ℤ → G}
    (h0 : F 0 = F' 0)
    (hF : ∀ n, F (n + 1) = F n * edge n)
    (hF' : ∀ n, F' (n + 1) = F' n * edge n) :
    ∀ n, F n = F' n := by
  intro n
  induction n using Int.induction_on with
  | zero => exact h0
  | succ n ih => rw [hF, hF', ih]
  | pred n ih =>
    apply mul_right_cancel (b := edge (-(n : ℤ) - 1))
    rw [← hF, ← hF', show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega]
    exact ih



namespace FlatGridEdges

variable (E : FlatGridEdges G)

private theorem rowProduct_vertical (i j : ℤ) :
    lineProduct (fun k => E.horizontal k j) i * E.vertical i j =
      E.vertical 0 j * lineProduct (fun k => E.horizontal k (j + 1)) i := by
  apply lineRecurrence_unique (edge := fun k => E.horizontal k (j + 1)) _ _ _ i
  · simp
  · intro n
    rw [lineProduct_step, mul_assoc, E.square, ← mul_assoc]
  · intro n
    rw [lineProduct_step, mul_assoc]





theorem potential_step_horizontal (i j : ℤ) :
    E.potential (i + 1) j = E.potential i j * E.horizontal i j := by
  simp only [potential, lineProduct_step, mul_assoc]

theorem potential_step_vertical (i j : ℤ) :
    E.potential i (j + 1) = E.potential i j * E.vertical i j := by
  rw [potential, lineProduct_step, mul_assoc, ← E.rowProduct_vertical, ← mul_assoc]
  rfl

private theorem gridRecurrence_unique {F F' : ℤ → ℤ → G}
    (h0 : F 0 0 = F' 0 0)
    (hFH : ∀ i j, F (i + 1) j = F i j * E.horizontal i j)
    (hFV : ∀ i j, F i (j + 1) = F i j * E.vertical i j)
    (hFH' : ∀ i j, F' (i + 1) j = F' i j * E.horizontal i j)
    (hFV' : ∀ i j, F' i (j + 1) = F' i j * E.vertical i j)
    (i j : ℤ) : F i j = F' i j := by
  have hcol := lineRecurrence_unique h0 (hFV 0) (hFV' 0) j
  exact lineRecurrence_unique (edge := fun k => E.horizontal k j)
    (F := fun k => F k j) (F' := fun k => F' k j)
    hcol (fun k => hFH k j) (fun k => hFH' k j) i



/-- Integration adds along translated paths. This is the group cocycle identity. -/
theorem potential_add (a b i j : ℤ) :
    E.potential (a + i) (b + j) =
      E.potential a b * (E.translated a b).potential i j := by
  apply (E.translated a b).gridRecurrence_unique
    (F := fun i j => E.potential (a + i) (b + j))
    (F' := fun i j => E.potential a b * (E.translated a b).potential i j) _ _ _ _ _ i j
  · simp
  · intro i j
    simpa [translated, add_assoc] using E.potential_step_horizontal (a + i) (b + j)
  · intro i j
    simpa [translated, add_assoc] using E.potential_step_vertical (a + i) (b + j)
  · intro i j
    change E.potential a b * (E.translated a b).potential (i + 1) j =
      E.potential a b * (E.translated a b).potential i j * (E.translated a b).horizontal i j
    rw [potential_step_horizontal, mul_assoc]
  · intro i j
    change E.potential a b * (E.translated a b).potential i (j + 1) =
      E.potential a b * (E.translated a b).potential i j * (E.translated a b).vertical i j
    rw [potential_step_vertical, mul_assoc]







end FlatGridEdges

end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings.BarCocycle

open BarFreeProduct











private theorem gridSite_add (a b i j : ℤ) :
    gridSite (a + i) (b + j) = gridSite a b + gridSite i j := by
  funext k
  fin_cases k <;> simp [gridSite]

private theorem barGridEdges_shift {p q : ℕ+} (x : TilingSpace (palette p q)) (a b : ℤ) :
    barGridEdges (shiftTiling (-gridSite a b) x) = (barGridEdges x).translated a b := by
  let h : BarFreeProduct (p : ℕ) (q : ℕ) := horizontalGenerator
  let v : BarFreeProduct (p : ℕ) (q : ℕ) := verticalGenerator
  ext i j
  · change horizontalEdge h v (shift (-gridSite a b) x.val) (gridSite i j) =
      horizontalEdge h v x.val (gridSite (a + i) (b + j))
    rw [gridSite_add, add_comm (gridSite a b)]
    simp [horizontalEdge, shift]
  · change verticalEdge h v (shift (-gridSite a b) x.val) (gridSite i j) =
      verticalEdge h v x.val (gridSite (a + i) (b + j))
    rw [gridSite_add, add_comm (gridSite a b)]
    simp [verticalEdge, shift]

theorem barPotential_add {p q : ℕ+} (x : TilingSpace (palette p q)) (a b i j : ℤ) :
    (barGridEdges x).potential (a + i) (b + j) =
      (barGridEdges x).potential a b *
        (barGridEdges (shiftTiling (-(![a, b] : Site 2)) x)).potential i j := by
  change _ = (barGridEdges x).potential a b *
    (barGridEdges (shiftTiling (-gridSite a b) x)).potential i j
  rw [barGridEdges_shift]
  exact (barGridEdges x).potential_add a b i j

end ContinuousRectangleTilings.BarCocycle

/-!
# Periodic rows and powers of the bar cocycle

Only the labels on the horizontal axis must be periodic. The complete tiling
need not be periodic in either direction.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

namespace FlatGridEdges

variable {G : Type*} [Group G]

/-- Agreement on the horizontal-axis edges gives agreement of potentials
on that axis, including negative coordinates. -/
theorem potential_eq_of_horizontal_zero_eq (E F : FlatGridEdges G)
    (hrow : ∀ i : ℤ, E.horizontal i 0 = F.horizontal i 0) (i : ℤ) :
    E.potential i 0 = F.potential i 0 := by
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih => rw [potential_step_horizontal, potential_step_horizontal, ih, hrow]
  | pred n ih =>
    apply mul_right_cancel (b := E.horizontal (-(n : ℤ) - 1) 0)
    rw [← potential_step_horizontal, hrow, ← potential_step_horizontal,
      show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega]
    exact ih

end FlatGridEdges

namespace BarCocycle

open BarFreeProduct



theorem barPotential_eq_of_row_eq {p q : ℕ+} (x y : TilingSpace (palette p q))
    (hrow : ∀ i : ℤ, x.val (![i, 0] : Site 2) = y.val (![i, 0] : Site 2)) (i : ℤ) :
    (barGridEdges x).potential i 0 = (barGridEdges y).potential i 0 := by
  apply FlatGridEdges.potential_eq_of_horizontal_zero_eq
  intro j
  change horizontalEdge (horizontalGenerator : BarFreeProduct (p : ℕ) (q : ℕ))
    verticalGenerator x.val (![j, 0] : Site 2) =
    horizontalEdge (horizontalGenerator : BarFreeProduct (p : ℕ) (q : ℕ))
      verticalGenerator y.val (![j, 0] : Site 2)
  simp only [horizontalEdge, hrow j]

/-- The group cocycle identity along a periodic row. -/
theorem barPotential_add_of_row_periodic {p q : ℕ+} (x : TilingSpace (palette p q))
    (m : ℤ) (hperiod : RowPeriodic x m) (i : ℤ) :
    (barGridEdges x).potential (m + i) 0 =
      (barGridEdges x).potential m 0 * (barGridEdges x).potential i 0 := by
  have hrow : ∀ j : ℤ,
      (shiftTiling (-(![m, 0] : Site 2)) x).val (![j, 0] : Site 2) =
        x.val (![j, 0] : Site 2) := by
    intro j
    change x.val ((![j, 0] : Site 2) - -(![m, 0] : Site 2)) = _
    rw [sub_neg_eq_add]
    have hs : (![j, 0] : Site 2) + (![m, 0] : Site 2) = (![j + m, 0] : Site 2) := by
      funext k
      fin_cases k <;> simp
    rw [hs]
    exact hperiod j
  have h := barPotential_add x m 0 i 0
  rw [barPotential_eq_of_row_eq _ _ hrow] at h
  simpa only [add_zero] using h

/-- Repeating a row period repeats the actual holonomy multiplicatively. -/
theorem barPotential_period_mul {p q : ℕ+} (x : TilingSpace (palette p q))
    (m : ℕ) (hperiod : RowPeriodic x (m : ℤ)) (n : ℕ) :
    (barGridEdges x).potential ((m * n : ℕ) : ℤ) 0 =
      ((barGridEdges x).potential (m : ℤ) 0) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := barPotential_add_of_row_periodic x (m : ℤ) hperiod ((m * n : ℕ) : ℤ)
    rw [ih] at h
    simpa only [Nat.mul_succ, Nat.cast_add, add_comm (m : ℤ), pow_succ'] using h









end BarCocycle

end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings.BarCocycle



private theorem rowSite_add (a b i j : ℤ) :
    rowSite i j + rowSite a b = rowSite (i + a) (j + b) := by
  funext k
  fin_cases k <;> simp [rowSite]

private theorem shiftTiling_rowSite {p q : ℕ+} (x : TilingSpace (palette p q))
    (a b i j : ℤ) :
    (shiftTiling (-rowSite a b) x).val (rowSite i j) =
      x.val (rowSite (i + a) (j + b)) := by
  change x.val (rowSite i j - -rowSite a b) = _
  rw [sub_neg_eq_add, rowSite_add]

private theorem rowPeriodic_repeat {p q : ℕ+} (x : TilingSpace (palette p q))
    (m : ℤ) (hx : RowPeriodic x m) (i : ℤ) (n : ℕ) :
    x.val (rowSite (i + m * n) 0) = x.val (rowSite i 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    exact (hx (i + m * n)).trans ih


private theorem verticalPotential_eq_of_column {p q : ℕ+} (x y : TilingSpace (palette p q))
    (height : ℕ)
    (hcol : ∀ j : ℕ, j < height → x.val (rowSite 0 j) = y.val (rowSite 0 j)) :
    (barGridEdges x).potential 0 (height : ℤ) = (barGridEdges y).potential 0 (height : ℤ) := by
  induction height with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, FlatGridEdges.potential_step_vertical, FlatGridEdges.potential_step_vertical]
    rw [ih (fun j hj => hcol j (hj.trans (Nat.lt_succ_self n)))]
    have he : (barGridEdges x).vertical 0 (n : ℤ) = (barGridEdges y).vertical 0 (n : ℤ) := by
      change verticalEdge (BarFreeProduct.horizontalGenerator : BarFreeProduct (p : ℕ) (q : ℕ))
        BarFreeProduct.verticalGenerator x.val (rowSite 0 n) =
        verticalEdge (BarFreeProduct.horizontalGenerator : BarFreeProduct (p : ℕ) (q : ℕ))
        BarFreeProduct.verticalGenerator y.val (rowSite 0 n)
      simp only [verticalEdge, hcol n (Nat.lt_succ_self n)]
    rw [he]

/-- Parallel periodic rows that occur in one tiling have conjugate powers,
with exponents evaluated over one common positive displacement. -/
theorem horizontal_rows_conjugate_powers_p2mProof_90391b70d20e {p q : ℕ+}
    (x y z : TilingSpace (palette p q)) (m n height : ℕ)
    (hx : RowPeriodic x (m : ℤ)) (hy : RowPeriodic y (n : ℤ))
    (hbottom : ∀ i : ℤ, z.val (![i, 0] : Site 2) = x.val (![i, 0] : Site 2))
    (htop : ∀ i : ℤ, z.val (![i, (height : ℤ)] : Site 2) = y.val (![i, 0] : Site 2)) :
    ∃ k : ℕ, 0 < k ∧ ∃ a : BarFreeProduct (p : ℕ) (q : ℕ),
      ((barGridEdges x).potential (m : ℤ) 0) ^ (n * k) =
        a * ((barGridEdges y).potential (n : ℤ) 0) ^ (m * k) * a⁻¹ := by
  letI : Finite (TileLabel (palette p q)) := Finite.of_injective
    (fun l : TileLabel (palette p q) => (⟨l.tile, l.offset⟩ : Σ R : ↥(palette p q), Offset R.val))
    (fun _ _ h => congrArg (fun r : Σ R : ↥(palette p q), Offset R.val =>
      (⟨r.1, r.2⟩ : TileLabel (palette p q))) h)
  let line (a : ℕ) (j : Fin height) := z.val (rowSite ((m * n * a : ℕ) : ℤ) (j.val : ℤ))
  obtain ⟨a, b, hab, hrep⟩ := Finite.exists_ne_map_eq_of_infinite line
  have hrr : ∃ a b : ℕ, a < b ∧ line a = line b := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, hrep⟩
    · exact ⟨b, a, h, hrep.symm⟩
  obtain ⟨a, b, hab', hrepeat⟩ := hrr
  let k := b - a
  let left := ((m * n * a : ℕ) : ℤ)
  let width := ((m * n * k : ℕ) : ℤ)
  have hwidth : left + width = ((m * n * b : ℕ) : ℤ) := by
    change ((m * n * a : ℕ) : ℤ) + ((m * n * (b - a) : ℕ) : ℤ) = _
    rw [← Nat.cast_add, ← Nat.mul_add, Nat.add_sub_of_le hab'.le]
  let w := shiftTiling (-rowSite left 0) z
  let top := shiftTiling (-rowSite 0 (height : ℤ)) w
  let right := shiftTiling (-rowSite width 0) w

  have hrow (i : ℤ) : w.val (rowSite i 0) = x.val (rowSite i 0) := by
    calc
      _ = z.val (rowSite (i + left) 0) := by
        simpa only [w, add_zero] using (shiftTiling_rowSite z left 0 i 0)
      _ = x.val (rowSite (i + left) 0) := hbottom _
      _ = _ := by
        simpa only [left, Nat.cast_mul, mul_assoc] using
          rowPeriodic_repeat x (m : ℤ) hx i (n * a)
  have hrowTop (i : ℤ) : top.val (rowSite i 0) = y.val (rowSite i 0) := by
    calc
      _ = w.val (rowSite i (height : ℤ)) := by
        simpa only [top, add_zero, zero_add] using (shiftTiling_rowSite w 0 (height : ℤ) i 0)
      _ = z.val (rowSite (i + left) (height : ℤ)) := by
        simpa only [w, add_zero] using (shiftTiling_rowSite z left 0 i (height : ℤ))
      _ = y.val (rowSite (i + left) 0) := htop _
      _ = _ := by
        simpa only [left, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using
          rowPeriodic_repeat y (n : ℤ) hy i (m * a)
  have hcolumn (j : ℕ) (hj : j < height) : right.val (rowSite 0 j) = w.val (rowSite 0 j) := by
    calc
      _ = w.val (rowSite width j) := by
        simpa only [right, add_zero, zero_add] using (shiftTiling_rowSite w width 0 0 (j : ℤ))
      _ = z.val (rowSite (width + left) j) := by
        simpa only [w, add_zero] using (shiftTiling_rowSite z left 0 width (j : ℤ))
      _ = z.val (rowSite left j) := by
        rw [add_comm width left, hwidth]
        exact (congrFun hrepeat (⟨j, hj⟩ : Fin height)).symm
      _ = _ := by
        simpa only [w, add_zero, zero_add] using (shiftTiling_rowSite z left 0 0 (j : ℤ)).symm

  have hB : (barGridEdges w).potential width 0 =
      ((barGridEdges x).potential (m : ℤ) 0) ^ (n * k) := by
    rw [barPotential_eq_of_row_eq w x hrow]
    simpa only [width, mul_assoc] using barPotential_period_mul x m hx (n * k)
  have hT : (barGridEdges top).potential width 0 =
      ((barGridEdges y).potential (n : ℤ) 0) ^ (m * k) := by
    rw [barPotential_eq_of_row_eq top y hrowTop]
    simpa only [width, mul_assoc, mul_comm, mul_left_comm] using
      barPotential_period_mul y n hy (m * k)
  have hRight := verticalPotential_eq_of_column right w height hcolumn
  have h1 := barPotential_add w width 0 0 (height : ℤ)
  have h2 := barPotential_add w 0 (height : ℤ) width 0
  simp only [add_zero, zero_add] at h1 h2
  have hgroup : (barGridEdges w).potential width 0 * (barGridEdges right).potential 0 (height : ℤ) =
      (barGridEdges w).potential 0 (height : ℤ) * (barGridEdges top).potential width 0 :=
    h1.symm.trans h2
  rw [hB, hRight, hT] at hgroup
  let a₀ := (barGridEdges w).potential 0 (height : ℤ)
  refine ⟨k, Nat.sub_pos_of_lt hab', a₀, ?_⟩
  apply mul_right_cancel (b := a₀)
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hgroup

end ContinuousRectangleTilings.BarCocycle

theorem solution : type_of% @ContinuousRectangleTilings.BarCocycle.horizontal_rows_conjugate_powers_p2mProof_90391b70d20e := @ContinuousRectangleTilings.BarCocycle.horizontal_rows_conjugate_powers_p2mProof_90391b70d20e
