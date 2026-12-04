-- Prove2me | Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
-- name    : RectangleTilingsReindex
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:05:55.152891+00:00
-- url     : https://prove2.me/theorems/65b8bcc3-5373-5398-8524-19ef66912e5e
-- title:
--   RectangleTilingsReindex

import Mathlib.Tactic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fin.Tuple.Basic
import Definitions.hex_51.hex_37.Def_RectangleTilingsSubdivision
import Definitions.hex_ec.hex_ef.Def_RectangleTilingsLayer
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

set_option autoImplicit false

namespace ContinuousRectangleTilings

variable {m n : ℕ}

/-- Reorder lattice coordinates along an equivalence of coordinate sets. -/
def reindexSite (e : Fin m ≃ Fin n) : Site n ≃+ Site m where
  toFun u := fun i => u (e i)
  invFun u := fun i => u (e.symm i)
  left_inv u := by funext i; simp
  right_inv u := by funext i; simp
  map_add' _ _ := rfl

@[simp] theorem reindexSite_apply (e : Fin m ≃ Fin n) (u : Site n) (i : Fin m) :
    reindexSite e u i = u (e i) := rfl

@[simp] theorem reindexSite_symm_apply (e : Fin m ≃ Fin n) (u : Site m) (i : Fin n) :
    (reindexSite e).symm u i = u (e.symm i) := rfl

def reindexBox (e : Fin m ≃ Fin n) (R : Box n) : Box m :=
  fun i => R (e i)

def reindexBoxEmbedding (e : Fin m ≃ Fin n) : Box n ↪ Box m where
  toFun := reindexBox e
  inj' := by
    intro R S h
    funext i
    simpa only [reindexBox, Equiv.apply_symm_apply] using congrFun h (e.symm i)

def reindexPalette (e : Fin m ≃ Fin n) (P : Finset (Box n)) : Finset (Box m) :=
  P.map (reindexBoxEmbedding e)

def reindexLabel (e : Fin m ≃ Fin n) {P : Finset (Box n)} (l : TileLabel P) :
    TileLabel (reindexPalette e P) where
  tile := ⟨reindexBox e l.tile.val,
    Finset.mem_map.mpr ⟨l.tile.val, l.tile.property, rfl⟩⟩
  offset := fun i => l.offset (e i)

 def unreindexOffset (e : Fin m ≃ Fin n) (R : Box n)
    (v : Offset (reindexBox e R)) : Offset R :=
  fun i => ⟨(v (e.symm i)).val, by
    simpa only [reindexBox, Equiv.apply_symm_apply] using (v (e.symm i)).isLt⟩

 theorem reindexLabel_unreindexOffset (e : Fin m ≃ Fin n)
    {P : Finset (Box n)} (l : TileLabel P)
    (v : Offset (reindexLabel e l).tile.val) :
    reindexLabel e (⟨l.tile, unreindexOffset e l.tile.val v⟩ : TileLabel P) =
      ⟨(reindexLabel e l).tile, v⟩ := by
  have hv : (fun i => unreindexOffset e l.tile.val v (e i)) = v := by
    funext i
    apply Fin.ext
    exact congrArg (fun j : Fin m => (v j).val) (e.symm_apply_apply i)
  change TileLabel.mk (reindexLabel e l).tile _ = _
  rw [hv]

 theorem unreindexSite_offset (e : Fin m ≃ Fin n) {P : Finset (Box n)}
    (l : TileLabel P) (u : Site m) (v : Offset (reindexLabel e l).tile.val) :
    (reindexSite e).symm
        (u - offsetVector (reindexLabel e l).offset + offsetVector v) =
      (reindexSite e).symm u - offsetVector l.offset +
        offsetVector (unreindexOffset e l.tile.val v) := by
  funext i
  have h : (l.offset (e (e.symm i))).val = (l.offset i).val :=
    congrArg (fun j : Fin n => (l.offset j).val) (e.apply_symm_apply i)
  simp only [reindexSite_symm_apply, Pi.add_apply, Pi.sub_apply, offsetVector,
    reindexLabel, unreindexOffset, h]

/-- Pull a free binary configuration back along the site-coordinate isomorphism. -/
def reindexFree (e : Fin m ≃ Fin n) (x : FreeBinaryShift m) : FreeBinaryShift n := by
  refine ⟨fun u => x.val (reindexSite e u), ?_⟩
  intro g hg
  apply (reindexSite e).injective
  change reindexSite e g = 0
  apply x.property
  funext u
  have h := congrFun hg ((reindexSite e).symm u)
  change x.val (reindexSite e ((reindexSite e).symm u - g)) =
    x.val (reindexSite e ((reindexSite e).symm u)) at h
  simpa only [map_sub, AddEquiv.apply_symm_apply] using h





/-- Reorder the sites, types, and offset coordinates of a tiling together. -/
def reindexTiling (e : Fin m ≃ Fin n) {P : Finset (Box n)} (x : TilingSpace P) :
    TilingSpace (reindexPalette e P) := by
  refine ⟨fun u => reindexLabel e (x.val ((reindexSite e).symm u)), ?_⟩
  intro u v
  let l := x.val ((reindexSite e).symm u)
  change reindexLabel e (x.val ((reindexSite e).symm
    (u - offsetVector (reindexLabel e l).offset + offsetVector v))) =
      ⟨(reindexLabel e l).tile, v⟩
  rw [unreindexSite_offset]
  have h := x.property ((reindexSite e).symm u) (unreindexOffset e l.tile.val v)
  change x.val ((reindexSite e).symm u - offsetVector l.offset +
    offsetVector (unreindexOffset e l.tile.val v)) = ⟨l.tile, _⟩ at h
  rw [h]
  exact reindexLabel_unreindexOffset e l v







@[simp] theorem reindex_axisBar (e : Fin m ≃ Fin n) (i : Fin n) (p : ℕ+) :
    reindexBox e (axisBar i p) = axisBar (e.symm i) p := by
  funext j
  simp only [reindexBox, axisBar, Equiv.apply_eq_iff_eq_symm_apply]

@[simp] theorem padBox_axisBar {r k : ℕ} (i : Fin r) (p : ℕ+) :
    padBox (k := k) (axisBar i p) = axisBar (i.castAdd k) p := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · simp [padBox, axisBar]
  · have h : a.natAdd r ≠ i.castAdd k := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    simp [padBox, axisBar, h]





end ContinuousRectangleTilings


