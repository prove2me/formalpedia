-- Prove2me | Definitions.hex_6e.hex_a3.Def_Tile_Blocks_Index_r3
-- name    : Tile_Blocks_Index_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T18:28:37.805572+00:00
-- url     : https://prove2.me/theorems/6ea38b44-fd24-466f-b291-39c2bc801a7e
-- title:
--   Tile.Blocks.Index
-- statement:
--   Module `Tile.Blocks.Index` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/Blocks/Index.lean

import Definitions.hex_be.hex_0a.Def_Tile_Geometry_Grid_r3
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Euclidean macroblock coordinates

Simulator macroblocks are indexed by coordinatewise Euclidean quotient at a
positive scale.  Remainders are genuine finite offsets, so negative cells use
floor-style blocks: at scale two, cell `-1` has block index `-1` and offset
`1`.  Translation laws are stated only for exact multiples of the scale.
-/

namespace Tile
namespace Blocks

/-- A finite within-block coordinate. -/
abbrev Offset (d : ℕ) (scale : ℕ+) := Fin d → Fin scale

/-- Integer value of a positive scale. -/
def scaleInt (scale : ℕ+) : ℤ := ((scale : ℕ) : ℤ)

theorem scaleInt_pos (scale : ℕ+) : 0 < scaleInt scale := by
  exact Int.natCast_pos.mpr scale.pos

theorem scaleInt_ne_zero (scale : ℕ+) : scaleInt scale ≠ 0 :=
  ne_of_gt (scaleInt_pos scale)

/-- Increasing a physical coordinate by one either preserves its Euclidean
block quotient or advances it by exactly one block. -/
theorem ediv_add_one_eq_or_eq_add_one (scale : ℕ+) (x : ℤ) :
    Int.ediv (x + 1) (scaleInt scale) = Int.ediv x (scaleInt scale) ∨
      Int.ediv (x + 1) (scaleInt scale) =
        Int.ediv x (scaleInt scale) + 1 := by
  let quotient := Int.ediv x (scaleInt scale)
  let remainder := Int.emod x (scaleInt scale)
  have hreconstruct : remainder + scaleInt scale * quotient = x := by
    exact Int.emod_add_mul_ediv x (scaleInt scale)
  have hremainderNonnegative : 0 ≤ remainder :=
    Int.emod_nonneg x (scaleInt_ne_zero scale)
  have hremainderLt : remainder < scaleInt scale := by
    change Int.emod x (scaleInt scale) < scaleInt scale
    have h := Int.emod_lt_abs x (scaleInt_ne_zero scale)
    rw [abs_of_pos (scaleInt_pos scale)] at h
    exact h
  by_cases hnext : remainder + 1 < scaleInt scale
  · left
    calc
      Int.ediv (x + 1) (scaleInt scale) =
          Int.ediv ((remainder + 1) + scaleInt scale * quotient)
            (scaleInt scale) := by congr 1; omega
      _ = Int.ediv (remainder + 1) (scaleInt scale) + quotient :=
        Int.add_mul_ediv_left _ _ (scaleInt_ne_zero scale)
      _ = quotient := by
        have hzero : Int.ediv (remainder + 1) (scaleInt scale) = 0 :=
          Int.ediv_eq_zero_of_lt (by omega) hnext
        rw [hzero]
        omega
  · right
    have hnextEq : remainder + 1 = scaleInt scale := by omega
    calc
      Int.ediv (x + 1) (scaleInt scale) =
          Int.ediv ((remainder + 1) + scaleInt scale * quotient)
            (scaleInt scale) := by congr 1; omega
      _ = Int.ediv (remainder + 1) (scaleInt scale) + quotient :=
        Int.add_mul_ediv_left _ _ (scaleInt_ne_zero scale)
      _ = quotient + 1 := by
        have hone : Int.ediv (scaleInt scale) (scaleInt scale) = 1 :=
          Int.ediv_self (scaleInt_ne_zero scale)
        rw [hnextEq, hone]
        omega

/-- Decreasing a physical coordinate by one either preserves its Euclidean
block quotient or retreats by exactly one block. -/
theorem ediv_sub_one_eq_or_eq_sub_one (scale : ℕ+) (x : ℤ) :
    Int.ediv (x - 1) (scaleInt scale) = Int.ediv x (scaleInt scale) ∨
      Int.ediv (x - 1) (scaleInt scale) =
        Int.ediv x (scaleInt scale) - 1 := by
  let quotient := Int.ediv x (scaleInt scale)
  let remainder := Int.emod x (scaleInt scale)
  have hreconstruct : remainder + scaleInt scale * quotient = x := by
    exact Int.emod_add_mul_ediv x (scaleInt scale)
  have hremainderNonnegative : 0 ≤ remainder :=
    Int.emod_nonneg x (scaleInt_ne_zero scale)
  have hremainderLt : remainder < scaleInt scale := by
    change Int.emod x (scaleInt scale) < scaleInt scale
    have h := Int.emod_lt_abs x (scaleInt_ne_zero scale)
    rw [abs_of_pos (scaleInt_pos scale)] at h
    exact h
  by_cases hzero : remainder = 0
  · right
    have hminusOne : Int.ediv (-1) (scaleInt scale) = -1 := by
      rw [Int.ediv_of_neg_of_pos (by omega) (scaleInt_pos scale)]
      simp [Int.zero_ediv]
    calc
      Int.ediv (x - 1) (scaleInt scale) =
          Int.ediv ((remainder - 1) + scaleInt scale * quotient)
            (scaleInt scale) := by congr 1; omega
      _ = Int.ediv (remainder - 1) (scaleInt scale) + quotient :=
        Int.add_mul_ediv_left _ _ (scaleInt_ne_zero scale)
      _ = quotient - 1 := by
        rw [hzero]
        change Int.ediv (-1) (scaleInt scale) + quotient = quotient - 1
        rw [hminusOne]
        omega
  · left
    have hnonnegative : 0 ≤ remainder - 1 := by omega
    have hlt : remainder - 1 < scaleInt scale := by omega
    calc
      Int.ediv (x - 1) (scaleInt scale) =
          Int.ediv ((remainder - 1) + scaleInt scale * quotient)
            (scaleInt scale) := by congr 1; omega
      _ = Int.ediv (remainder - 1) (scaleInt scale) + quotient :=
        Int.add_mul_ediv_left _ _ (scaleInt_ne_zero scale)
      _ = quotient := by
        have hzeroQuotient :
            Int.ediv (remainder - 1) (scaleInt scale) = 0 :=
          Int.ediv_eq_zero_of_lt hnonnegative hlt
        rw [hzeroQuotient]
        omega

/-- **The quotient advances only from the last residue.**  The converse of
`ediv_add_one_eq_or_eq_add_one`: a coordinate whose block quotient changes when
it is increased by one was already at the far end of its block. -/
theorem emod_eq_pred_of_ediv_add_one_ne (scale : ℕ+) (x : ℤ)
    (h : Int.ediv (x + 1) (scaleInt scale) ≠ Int.ediv x (scaleInt scale)) :
    Int.emod x (scaleInt scale) = scaleInt scale - 1 := by
  by_contra hne
  refine h ?_
  have hnonneg : 0 ≤ Int.emod x (scaleInt scale) :=
    Int.emod_nonneg x (scaleInt_ne_zero scale)
  have hlt : Int.emod x (scaleInt scale) < scaleInt scale := by
    have hh := Int.emod_lt_abs x (scaleInt_ne_zero scale)
    rwa [abs_of_pos (scaleInt_pos scale)] at hh
  have hnext : Int.emod x (scaleInt scale) + 1 < scaleInt scale := by omega
  have hrec :
      Int.emod x (scaleInt scale)
        + scaleInt scale * Int.ediv x (scaleInt scale) = x :=
    Int.emod_add_mul_ediv x (scaleInt scale)
  calc
    Int.ediv (x + 1) (scaleInt scale)
        = Int.ediv ((Int.emod x (scaleInt scale) + 1)
            + scaleInt scale * Int.ediv x (scaleInt scale)) (scaleInt scale) := by
          congr 1; omega
    _ = Int.ediv (Int.emod x (scaleInt scale) + 1) (scaleInt scale)
          + Int.ediv x (scaleInt scale) :=
        Int.add_mul_ediv_left _ _ (scaleInt_ne_zero scale)
    _ = Int.ediv x (scaleInt scale) := by
        have hz : Int.ediv (Int.emod x (scaleInt scale) + 1) (scaleInt scale) = 0 :=
          Int.ediv_eq_zero_of_lt (by omega) hnext
        rw [hz]
        omega

/-- **The quotient retreats only from the first residue.**  The converse of
`ediv_sub_one_eq_or_eq_sub_one`. -/
theorem emod_eq_zero_of_ediv_sub_one_ne (scale : ℕ+) (x : ℤ)
    (h : Int.ediv (x - 1) (scaleInt scale) ≠ Int.ediv x (scaleInt scale)) :
    Int.emod x (scaleInt scale) = 0 := by
  by_contra hne
  refine h ?_
  have hnonneg : 0 ≤ Int.emod x (scaleInt scale) :=
    Int.emod_nonneg x (scaleInt_ne_zero scale)
  have hlt : Int.emod x (scaleInt scale) < scaleInt scale := by
    have hh := Int.emod_lt_abs x (scaleInt_ne_zero scale)
    rwa [abs_of_pos (scaleInt_pos scale)] at hh
  have hrec :
      Int.emod x (scaleInt scale)
        + scaleInt scale * Int.ediv x (scaleInt scale) = x :=
    Int.emod_add_mul_ediv x (scaleInt scale)
  calc
    Int.ediv (x - 1) (scaleInt scale)
        = Int.ediv ((Int.emod x (scaleInt scale) - 1)
            + scaleInt scale * Int.ediv x (scaleInt scale)) (scaleInt scale) := by
          congr 1; omega
    _ = Int.ediv (Int.emod x (scaleInt scale) - 1) (scaleInt scale)
          + Int.ediv x (scaleInt scale) :=
        Int.add_mul_ediv_left _ _ (scaleInt_ne_zero scale)
    _ = Int.ediv x (scaleInt scale) := by
        have hz : Int.ediv (Int.emod x (scaleInt scale) - 1) (scaleInt scale) = 0 :=
          Int.ediv_eq_zero_of_lt (by omega) (by omega)
        rw [hz]
        omega

/-- Coordinatewise Euclidean macroblock index. -/
def blockIndex {d : ℕ} (scale : ℕ+) (p : Geometry.Position d) :
    Geometry.Position d := fun i => Int.ediv (p i) (scaleInt scale)

/-- Physical grid adjacency can cross at most one macroblock face.  This is
the arithmetic bridge from cell-level bonds to the block diagrams used by
clean-mapping arguments. -/
theorem blockIndex_eq_or_adjacent_of_adjacent {d : ℕ} (scale : ℕ+)
    {p q : Geometry.Position d} (hadjacent : Geometry.Adjacent p q) :
    blockIndex scale p = blockIndex scale q ∨
      Geometry.Adjacent (blockIndex scale p) (blockIndex scale q) := by
  rcases hadjacent with ⟨direction, rfl⟩
  cases hsign : direction.sign
  · rcases ediv_sub_one_eq_or_eq_sub_one scale (p direction.axis) with
      hsame | hprevious
    · left
      ext i
      by_cases hi : i = direction.axis
      · subst i
        simpa [blockIndex, Geometry.Position.translate,
          Geometry.Direction.step, Geometry.AxisSign.coefficient, hsign,
          sub_eq_add_neg, add_comm]
          using hsame.symm
      · simp [blockIndex, Geometry.Position.translate,
          Geometry.Direction.step, Geometry.AxisSign.coefficient, hsign, hi]
    · right
      refine ⟨direction, ?_⟩
      ext i
      by_cases hi : i = direction.axis
      · subst i
        simpa [blockIndex, Geometry.Position.translate,
          Geometry.Direction.step, Geometry.AxisSign.coefficient, hsign,
          sub_eq_add_neg, add_comm]
          using hprevious
      · simp [blockIndex, Geometry.Position.translate,
          Geometry.Direction.step, Geometry.AxisSign.coefficient, hsign, hi]
  · rcases ediv_add_one_eq_or_eq_add_one scale (p direction.axis) with
      hsame | hnext
    · left
      ext i
      by_cases hi : i = direction.axis
      · subst i
        simpa [blockIndex, Geometry.Position.translate,
          Geometry.Direction.step, Geometry.AxisSign.coefficient, hsign,
          add_comm]
          using hsame.symm
      · simp [blockIndex, Geometry.Position.translate,
          Geometry.Direction.step, Geometry.AxisSign.coefficient, hsign, hi]
    · right
      refine ⟨direction, ?_⟩
      ext i
      by_cases hi : i = direction.axis
      · subst i
        simpa [blockIndex, Geometry.Position.translate,
          Geometry.Direction.step, Geometry.AxisSign.coefficient, hsign,
          add_comm]
          using hnext
      · simp [blockIndex, Geometry.Position.translate,
          Geometry.Direction.step, Geometry.AxisSign.coefficient, hsign, hi]

/-- Coordinatewise Euclidean remainder as an integer vector. -/
def offsetInt {d : ℕ} (scale : ℕ+) (p : Geometry.Position d) :
    Geometry.Position d := fun i => Int.emod (p i) (scaleInt scale)

/-- **A cell whose block index changes across one face already sits at that
face of its own block.**

This is the arithmetic content of "the far end of a bond into a fresh macroblock
is on the perimeter of its own macroblock": pure Euclidean division, no atlas,
no gadget layout, no assumption about the construction.  The residue is the last
one along the axis when the face points forward and the first one when it points
back. -/
theorem offsetInt_eq_of_blockIndex_translate_ne {d : ℕ} (scale : ℕ+)
    (p : Geometry.Position d) (e : Geometry.Direction d)
    (h : blockIndex scale (Geometry.Position.translate e.step p)
      ≠ blockIndex scale p) :
    offsetInt scale p e.axis =
      match e.sign with
      | Geometry.AxisSign.positive => scaleInt scale - 1
      | Geometry.AxisSign.negative => 0 := by
  have haxis :
      Int.ediv (Geometry.Position.translate e.step p e.axis) (scaleInt scale)
        ≠ Int.ediv (p e.axis) (scaleInt scale) := by
    intro hc
    refine h (funext fun i => ?_)
    by_cases hi : i = e.axis
    · subst hi; exact hc
    · have hz : e.step i = 0 := Pi.single_eq_of_ne hi _
      simp [blockIndex, Geometry.Position.translate_apply, hz]
  have hval : Geometry.Position.translate e.step p e.axis
      = p e.axis + e.sign.coefficient := by
    simp [Geometry.Position.translate_apply, Geometry.Direction.step]
    omega
  rw [hval] at haxis
  cases hsign : e.sign with
  | positive =>
    rw [hsign] at haxis
    simp only [Geometry.AxisSign.coefficient] at haxis
    show Int.emod (p e.axis) (scaleInt scale) = scaleInt scale - 1
    exact emod_eq_pred_of_ediv_add_one_ne scale (p e.axis) haxis
  | negative =>
    rw [hsign] at haxis
    simp only [Geometry.AxisSign.coefficient] at haxis
    have hrw : p e.axis + (-1 : ℤ) = p e.axis - 1 := by omega
    rw [hrw] at haxis
    show Int.emod (p e.axis) (scaleInt scale) = 0
    exact emod_eq_zero_of_ediv_sub_one_ne scale (p e.axis) haxis

/-- Coordinatewise Euclidean remainder packaged in the finite block range. -/
def offset {d : ℕ} (scale : ℕ+) (p : Geometry.Position d) :
    Offset d scale := fun i => by
  have hnonneg : 0 ≤ Int.emod (p i) (scaleInt scale) :=
    Int.emod_nonneg _ (scaleInt_ne_zero scale)
  have hltInt : Int.emod (p i) (scaleInt scale) < scaleInt scale := by
    have h := Int.emod_lt_abs (p i) (scaleInt_ne_zero scale)
    rw [abs_of_pos (scaleInt_pos scale)] at h
    exact h
  exact ⟨(Int.emod (p i) (scaleInt scale)).toNat,
    (Int.toNat_lt hnonneg).mpr hltInt⟩

/-- Physical origin of a macroblock. -/
def origin {d : ℕ} (scale : ℕ+) (q : Geometry.Position d) :
    Geometry.Position d := fun i => scaleInt scale * q i

/-- Physical cell selected by a block index and finite offset. -/
def cellOf {d : ℕ} (scale : ℕ+) (q : Geometry.Position d)
    (r : Offset d scale) : Geometry.Position d := fun i =>
  scaleInt scale * q i + ((r i : ℕ) : ℤ)

/-- A cell address is its macroblock index together with its finite offset. -/
def address {d : ℕ} (scale : ℕ+) (p : Geometry.Position d) :
    Geometry.Position d × Offset d scale :=
  (blockIndex scale p, offset scale p)

theorem offsetInt_nonneg {d : ℕ} (scale : ℕ+)
    (p : Geometry.Position d) (i : Fin d) :
    0 ≤ offsetInt scale p i :=
  Int.emod_nonneg _ (scaleInt_ne_zero scale)

theorem offsetInt_lt {d : ℕ} (scale : ℕ+)
    (p : Geometry.Position d) (i : Fin d) :
    offsetInt scale p i < scaleInt scale := by
  change Int.emod (p i) (scaleInt scale) < scaleInt scale
  have h := Int.emod_lt_abs (p i) (scaleInt_ne_zero scale)
  rw [abs_of_pos (scaleInt_pos scale)] at h
  exact h

/-- The finite offset coerces back to the integer Euclidean remainder. -/
theorem offset_coe {d : ℕ} (scale : ℕ+)
    (p : Geometry.Position d) (i : Fin d) :
    (((offset scale p i : Fin scale) : ℕ) : ℤ) = offsetInt scale p i := by
  change (((Int.emod (p i) (scaleInt scale)).toNat : ℕ) : ℤ) =
    Int.emod (p i) (scaleInt scale)
  exact Int.toNat_of_nonneg
    (Int.emod_nonneg (p i) (scaleInt_ne_zero scale))

/-- Euclidean quotient and remainder reconstruct every physical cell. -/
theorem cellOf_address {d : ℕ} (scale : ℕ+)
    (p : Geometry.Position d) :
    cellOf scale (blockIndex scale p) (offset scale p) = p := by
  ext i
  change scaleInt scale * Int.ediv (p i) (scaleInt scale) +
      (((offset scale p i : Fin scale) : ℕ) : ℤ) = p i
  rw [offset_coe]
  exact Int.mul_ediv_add_emod (p i) (scaleInt scale)

/-- Exact coordinate interval denoted by one Euclidean block index. -/
theorem coordinate_bounds_of_blockIndex_eq {d : ℕ} (scale : ℕ+)
    (p : Geometry.Position d) (i : Fin d) (q : ℤ)
    (hindex : blockIndex scale p i = q) :
    scaleInt scale * q ≤ p i ∧
      p i < scaleInt scale * (q + 1) := by
  have hdecomposition := congrFun (cellOf_address scale p) i
  change scaleInt scale * blockIndex scale p i +
      (((offset scale p i : Fin scale) : ℕ) : ℤ) = p i at hdecomposition
  have hoffsetNonnegative :
      0 ≤ (((offset scale p i : Fin scale) : ℕ) : ℤ) := by positivity
  have hoffsetLt :
      (((offset scale p i : Fin scale) : ℕ) : ℤ) < scaleInt scale := by
    change (((offset scale p i : Fin scale) : ℕ) : ℤ) <
      ((scale : ℕ) : ℤ)
    exact_mod_cast (offset scale p i).isLt
  rw [hindex] at hdecomposition
  unfold scaleInt at hdecomposition hoffsetLt ⊢
  constructor
  · calc
      ((scale : ℕ) : ℤ) * q ≤
          ((scale : ℕ) : ℤ) * q +
            (((offset scale p i : Fin scale) : ℕ) : ℤ) := by omega
      _ = p i := hdecomposition
  · calc
      p i = ((scale : ℕ) : ℤ) * q +
          (((offset scale p i : Fin scale) : ℕ) : ℤ) :=
        hdecomposition.symm
      _ < ((scale : ℕ) : ℤ) * q + ((scale : ℕ) : ℤ) := by
        omega
      _ = ((scale : ℕ) : ℤ) * (q + 1) := by
        rw [mul_add]
        simp

/-- Scalar uniqueness of a positive-scale block quotient and offset. -/
theorem ediv_emod_cell (scale : ℕ+) (q : ℤ) (r : Fin scale) :
    Int.ediv (scaleInt scale * q + ((r : ℕ) : ℤ)) (scaleInt scale) = q ∧
      Int.emod (scaleInt scale * q + ((r : ℕ) : ℤ))
        (scaleInt scale) = ((r : ℕ) : ℤ) := by
  apply (Int.ediv_emod_unique (scaleInt_pos scale)).mpr
  refine ⟨by ac_rfl, by positivity, ?_⟩
  change ((r : ℕ) : ℤ) < ((scale : ℕ) : ℤ)
  exact_mod_cast r.isLt

@[simp]
theorem blockIndex_cellOf {d : ℕ} (scale : ℕ+)
    (q : Geometry.Position d) (r : Offset d scale) :
    blockIndex scale (cellOf scale q r) = q := by
  ext i
  exact (ediv_emod_cell scale (q i) (r i)).1

@[simp]
theorem offset_cellOf {d : ℕ} (scale : ℕ+)
    (q : Geometry.Position d) (r : Offset d scale) :
    offset scale (cellOf scale q r) = r := by
  funext i
  apply Fin.ext
  change (Int.emod
      (scaleInt scale * q i + ((r i : ℕ) : ℤ))
      (scaleInt scale)).toNat = r i
  rw [(ediv_emod_cell scale (q i) (r i)).2]
  simp

@[simp]
theorem address_cellOf {d : ℕ} (scale : ℕ+)
    (q : Geometry.Position d) (r : Offset d scale) :
    address scale (cellOf scale q r) = (q, r) := by
  simp [address]

/-- Euclidean block addressing is an exact equivalence, not a visual
partition convention. -/
def addressEquiv {d : ℕ} (scale : ℕ+) :
    Geometry.Position d ≃ Geometry.Position d × Offset d scale where
  toFun := address scale
  invFun qr := cellOf scale qr.1 qr.2
  left_inv := cellOf_address scale
  right_inv qr := by cases qr; simp

/-- Physical displacement corresponding to a macroblock displacement. -/
def scaleVector {d : ℕ} (scale : ℕ+)
    (k : Geometry.Position d) : Geometry.Position d := fun i =>
  scaleInt scale * k i

@[simp]
theorem scaleVector_neg {d : ℕ} (scale : ℕ+)
    (k : Geometry.Position d) :
    scaleVector scale (-k) = -scaleVector scale k := by
  ext i
  simp [scaleVector]

/-- Exact scale-aligned translations shift block indices by the advertised
macroblock vector. -/
theorem blockIndex_translate_scale {d : ℕ} (scale : ℕ+)
    (k p : Geometry.Position d) :
    blockIndex scale (Geometry.Position.translate (scaleVector scale k) p) =
      Geometry.Position.translate k (blockIndex scale p) := by
  ext i
  calc
    Int.ediv (scaleInt scale * k i + p i) (scaleInt scale) =
        Int.ediv (p i + scaleInt scale * k i) (scaleInt scale) := by
          congr 1
          ac_rfl
    _ = Int.ediv (p i) (scaleInt scale) + k i :=
      Int.add_mul_ediv_left (p i) (k i) (scaleInt_ne_zero scale)
    _ = k i + Int.ediv (p i) (scaleInt scale) := add_comm _ _

/-- Translating backward by a scale-aligned macroblock vector subtracts that
macroblock vector from the block address. -/
theorem blockIndex_translate_neg_scale {d : ℕ} (scale : ℕ+)
    (k p : Geometry.Position d) :
    blockIndex scale
        (Geometry.Position.translate (-scaleVector scale k) p) =
      Geometry.Position.translate (-k) (blockIndex scale p) := by
  rw [← scaleVector_neg]
  exact blockIndex_translate_scale scale (-k) p

/-- Exact scale-aligned translations preserve every within-block offset. -/
theorem offset_translate_scale {d : ℕ} (scale : ℕ+)
    (k p : Geometry.Position d) :
    offset scale (Geometry.Position.translate (scaleVector scale k) p) =
      offset scale p := by
  funext i
  apply Fin.ext
  change (Int.emod (scaleInt scale * k i + p i) (scaleInt scale)).toNat =
    (Int.emod (p i) (scaleInt scale)).toNat
  congr 1
  calc
    Int.emod (scaleInt scale * k i + p i) (scaleInt scale) =
        Int.emod (p i + scaleInt scale * k i) (scaleInt scale) := by
          congr 1
          ac_rfl
    _ = Int.emod (p i) (scaleInt scale) :=
      Int.add_mul_emod_self_left (p i) (scaleInt scale) (k i)

/-- The finite set of physical cells in one macroblock. -/
def cells {d : ℕ} (scale : ℕ+) (q : Geometry.Position d) :
    Finset (Geometry.Position d) :=
  Finset.univ.image (cellOf scale q)

theorem cellOf_injective {d : ℕ} (scale : ℕ+)
    (q : Geometry.Position d) :
    Function.Injective (cellOf scale q) := by
  intro r s h
  have := congrArg (offset scale) h
  simpa using this

/-- A physical cell belongs to a block exactly when Euclidean lookup returns
that block index. -/
theorem mem_cells_iff {d : ℕ} (scale : ℕ+)
    (q p : Geometry.Position d) :
    p ∈ cells scale q ↔ blockIndex scale p = q := by
  constructor
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
    exact blockIndex_cellOf scale q r
  · intro hp
    apply Finset.mem_image.mpr
    refine ⟨offset scale p, Finset.mem_univ _, ?_⟩
    rw [← hp]
    exact cellOf_address scale p

/-- Every macroblock contains exactly `scale ^ d` physical cells. -/
theorem card_cells {d : ℕ} (scale : ℕ+)
    (q : Geometry.Position d) :
    (cells scale q).card = (scale : ℕ) ^ d := by
  rw [cells, Finset.card_image_of_injective _ (cellOf_injective scale q)]
  simp

/-- Every physical cell belongs to exactly one macroblock. -/
theorem existsUnique_mem_cells {d : ℕ} (scale : ℕ+)
    (p : Geometry.Position d) :
    ∃! q, p ∈ cells scale q := by
  refine ⟨blockIndex scale p, (mem_cells_iff scale _ _).mpr rfl, ?_⟩
  intro q hq
  exact (mem_cells_iff scale q p).mp hq |>.symm

/-- Distinct macroblock indices have disjoint physical cells. -/
theorem cells_disjoint {d : ℕ} (scale : ℕ+)
    {q r : Geometry.Position d} (hne : q ≠ r) :
    Disjoint (cells scale q) (cells scale r) := by
  rw [Finset.disjoint_left]
  intro p hpq hpr
  apply hne
  exact ((mem_cells_iff scale q p).mp hpq).symm.trans
    ((mem_cells_iff scale r p).mp hpr)

/-! ## Sharp block-crossing criterion

`blockIndex_eq_or_adjacent_of_adjacent` records that a unit step crosses at
most one macroblock face, but it discards the criterion deciding which of the
two cases occurs.  Role censuses need that criterion: a step stays inside the
current macroblock unless it is taken from the extreme cell of the block in
the step's own direction, and in the crossing case the block index moves by
exactly the same unit step.  Everything here is Euclidean division arithmetic
stated as an equivalence rather than as a disjunction. -/

/-- Shifting a coordinate by an amount that keeps its remainder in range leaves
the Euclidean quotient unchanged. -/
theorem ediv_add_eq_self (scale : ℕ+) (x c : ℤ)
    (hlow : 0 ≤ Int.emod x (scaleInt scale) + c)
    (hhigh : Int.emod x (scaleInt scale) + c < scaleInt scale) :
    Int.ediv (x + c) (scaleInt scale) = Int.ediv x (scaleInt scale) := by
  have hreconstruct :
      Int.emod x (scaleInt scale) +
          scaleInt scale * Int.ediv x (scaleInt scale) = x :=
    Int.emod_add_mul_ediv x (scaleInt scale)
  calc
    Int.ediv (x + c) (scaleInt scale)
        = Int.ediv ((Int.emod x (scaleInt scale) + c) +
            scaleInt scale * Int.ediv x (scaleInt scale)) (scaleInt scale) := by
          congr 1
          omega
    _ = Int.ediv (Int.emod x (scaleInt scale) + c) (scaleInt scale) +
          Int.ediv x (scaleInt scale) :=
      Int.add_mul_ediv_left _ _ (scaleInt_ne_zero scale)
    _ = Int.ediv x (scaleInt scale) := by
        have hzero :
            Int.ediv (Int.emod x (scaleInt scale) + c) (scaleInt scale) = 0 :=
          Int.ediv_eq_zero_of_lt hlow hhigh
        rw [hzero]
        omega

/-- Shifting a coordinate just past the top of its block advances the Euclidean
quotient by exactly one. -/
theorem ediv_add_eq_succ (scale : ℕ+) (x c : ℤ)
    (hlow : scaleInt scale ≤ Int.emod x (scaleInt scale) + c)
    (hhigh : Int.emod x (scaleInt scale) + c < 2 * scaleInt scale) :
    Int.ediv (x + c) (scaleInt scale) = Int.ediv x (scaleInt scale) + 1 := by
  have hbase :
      Int.ediv (x + (c - scaleInt scale)) (scaleInt scale) =
        Int.ediv x (scaleInt scale) :=
    ediv_add_eq_self scale x (c - scaleInt scale) (by omega) (by omega)
  calc
    Int.ediv (x + c) (scaleInt scale)
        = Int.ediv ((x + (c - scaleInt scale)) + scaleInt scale * 1)
            (scaleInt scale) := by
          congr 1
          omega
    _ = Int.ediv (x + (c - scaleInt scale)) (scaleInt scale) + 1 :=
      Int.add_mul_ediv_left _ _ (scaleInt_ne_zero scale)
    _ = Int.ediv x (scaleInt scale) + 1 := by rw [hbase]

/-- Shifting a coordinate just below the bottom of its block retreats the
Euclidean quotient by exactly one. -/
theorem ediv_add_eq_pred (scale : ℕ+) (x c : ℤ)
    (hlow : -scaleInt scale ≤ Int.emod x (scaleInt scale) + c)
    (hhigh : Int.emod x (scaleInt scale) + c < 0) :
    Int.ediv (x + c) (scaleInt scale) = Int.ediv x (scaleInt scale) - 1 := by
  have hbase :
      Int.ediv (x + (c + scaleInt scale)) (scaleInt scale) =
        Int.ediv x (scaleInt scale) :=
    ediv_add_eq_self scale x (c + scaleInt scale) (by omega) (by omega)
  calc
    Int.ediv (x + c) (scaleInt scale)
        = Int.ediv ((x + (c + scaleInt scale)) + scaleInt scale * (-1))
            (scaleInt scale) := by
          congr 1
          omega
    _ = Int.ediv (x + (c + scaleInt scale)) (scaleInt scale) + (-1) :=
      Int.add_mul_ediv_left _ _ (scaleInt_ne_zero scale)
    _ = Int.ediv x (scaleInt scale) - 1 := by
        rw [hbase]
        omega

/-- The integer remainder vector evaluated at one axis. -/
theorem offsetInt_apply {d : ℕ} (scale : ℕ+) (p : Geometry.Position d)
    (i : Fin d) :
    offsetInt scale p i = Int.emod (p i) (scaleInt scale) := rfl

private theorem translate_step_apply_axis {d : ℕ} (e : Geometry.Direction d)
    (p : Geometry.Position d) :
    Geometry.Position.translate e.step p e.axis =
      p e.axis + e.sign.coefficient := by
  simp [Geometry.Position.translate, Geometry.Direction.step]
  omega

private theorem translate_step_apply_of_ne {d : ℕ} (e : Geometry.Direction d)
    (p : Geometry.Position d) {i : Fin d} (hi : i ≠ e.axis) :
    Geometry.Position.translate e.step p i = p i := by
  simp [Geometry.Position.translate, Geometry.Direction.step,
    Pi.single_eq_of_ne hi]

/-- A unit step that stays inside its own macroblock: the shifted remainder is
still a legal remainder.  For a positive step this says the cell is not the
last one of its block on that axis; for a negative step, not the first. -/
def InteriorStep {d : ℕ} (scale : ℕ+) (p : Geometry.Position d)
    (e : Geometry.Direction d) : Prop :=
  0 ≤ offsetInt scale p e.axis + e.sign.coefficient ∧
    offsetInt scale p e.axis + e.sign.coefficient < scaleInt scale

instance {d : ℕ} (scale : ℕ+) (p : Geometry.Position d)
    (e : Geometry.Direction d) : Decidable (InteriorStep scale p e) := by
  unfold InteriorStep
  infer_instance

/-- An interior unit step does not change the macroblock index. -/
theorem blockIndex_translate_step_of_interior {d : ℕ} (scale : ℕ+)
    {p : Geometry.Position d} {e : Geometry.Direction d}
    (hinterior : InteriorStep scale p e) :
    blockIndex scale (Geometry.Position.translate e.step p) =
      blockIndex scale p := by
  obtain ⟨hlow, hhigh⟩ := hinterior
  rw [offsetInt_apply] at hlow hhigh
  ext i
  by_cases hi : i = e.axis
  · subst hi
    show Int.ediv (Geometry.Position.translate e.step p e.axis)
        (scaleInt scale) = Int.ediv (p e.axis) (scaleInt scale)
    rw [translate_step_apply_axis]
    exact ediv_add_eq_self scale (p e.axis) e.sign.coefficient hlow hhigh
  · show Int.ediv (Geometry.Position.translate e.step p i) (scaleInt scale)
      = Int.ediv (p i) (scaleInt scale)
    rw [translate_step_apply_of_ne e p hi]

/-- A unit step that leaves its macroblock moves the macroblock index by
exactly the same unit step. -/
theorem blockIndex_translate_step_of_not_interior {d : ℕ} (scale : ℕ+)
    {p : Geometry.Position d} {e : Geometry.Direction d}
    (hcross : ¬ InteriorStep scale p e) :
    blockIndex scale (Geometry.Position.translate e.step p) =
      Geometry.Position.translate e.step (blockIndex scale p) := by
  have hnonneg : 0 ≤ Int.emod (p e.axis) (scaleInt scale) :=
    Int.emod_nonneg _ (scaleInt_ne_zero scale)
  have hlt : Int.emod (p e.axis) (scaleInt scale) < scaleInt scale := by
    have h := Int.emod_lt_abs (p e.axis) (scaleInt_ne_zero scale)
    rwa [abs_of_pos (scaleInt_pos scale)] at h
  have hspos : 0 < scaleInt scale := scaleInt_pos scale
  have hcross' :
      ¬ (0 ≤ Int.emod (p e.axis) (scaleInt scale) + e.sign.coefficient ∧
          Int.emod (p e.axis) (scaleInt scale) + e.sign.coefficient <
            scaleInt scale) := by
    rw [InteriorStep, offsetInt_apply] at hcross
    exact hcross
  ext i
  by_cases hi : i = e.axis
  · subst hi
    show Int.ediv (Geometry.Position.translate e.step p e.axis)
        (scaleInt scale) =
      Geometry.Position.translate e.step (blockIndex scale p) e.axis
    rw [translate_step_apply_axis, translate_step_apply_axis]
    cases hs : e.sign with
    | negative =>
        have hzero : Int.emod (p e.axis) (scaleInt scale) = 0 := by
          rw [hs] at hcross'
          simp only [Geometry.AxisSign.coefficient] at hcross'
          omega
        show Int.ediv (p e.axis + (-1)) (scaleInt scale) =
          Int.ediv (p e.axis) (scaleInt scale) + (-1)
        rw [ediv_add_eq_pred scale (p e.axis) (-1) (by omega) (by omega)]
        omega
    | positive =>
        have htop :
            Int.emod (p e.axis) (scaleInt scale) + 1 = scaleInt scale := by
          rw [hs] at hcross'
          simp only [Geometry.AxisSign.coefficient] at hcross'
          omega
        show Int.ediv (p e.axis + 1) (scaleInt scale) =
          Int.ediv (p e.axis) (scaleInt scale) + 1
        exact ediv_add_eq_succ scale (p e.axis) 1 (by omega) (by omega)
  · show Int.ediv (Geometry.Position.translate e.step p i) (scaleInt scale)
      = Geometry.Position.translate e.step (blockIndex scale p) i
    rw [translate_step_apply_of_ne e p hi,
      translate_step_apply_of_ne e (blockIndex scale p) hi]
    rfl

/-- The sharp criterion: a unit step keeps the macroblock index exactly when
the shifted remainder is still a legal remainder. -/
theorem blockIndex_translate_step_eq_iff {d : ℕ} (scale : ℕ+)
    (p : Geometry.Position d) (e : Geometry.Direction d) :
    blockIndex scale (Geometry.Position.translate e.step p) =
        blockIndex scale p ↔ InteriorStep scale p e := by
  refine ⟨fun heq => ?_, blockIndex_translate_step_of_interior scale⟩
  by_contra hcross
  rw [blockIndex_translate_step_of_not_interior scale hcross] at heq
  have haxis := congrFun heq e.axis
  rw [translate_step_apply_axis] at haxis
  exact e.sign.coefficient_ne_zero (by omega)

/-- Executable negative-coordinate sanity check for the frozen Euclidean
semantics. -/
example : Int.ediv (-1) 2 = -1 ∧ Int.emod (-1) 2 = 1 := by
  norm_num [Int.ediv, Int.emod]

end Blocks
end Tile


