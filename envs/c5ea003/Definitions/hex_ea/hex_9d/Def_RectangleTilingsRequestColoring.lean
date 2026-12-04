-- Prove2me | Definitions.hex_ea.hex_9d.Def_RectangleTilingsRequestColoring
-- name    : RectangleTilingsRequestColoring
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:41:38.847492+00:00
-- url     : https://prove2.me/theorems/ea9d71f6-f321-5ab5-bfa7-21fdf5098060
-- title:
--   RectangleTilingsRequestColoring

import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers

/-!
# A local conflict palette for carrier requests

Requests at a site have ordered chart-relative descriptors. An auxiliary
box supplies the origin for grid-cell coordinates. Order the requests in
one cell by their offsets and descriptors to obtain a finite rank.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

noncomputable section

variable {d : ℕ} {κ : Type*} [LinearOrder κ]

/-- Requests within radius `N`, recorded at offsets from the supplied center. -/
def requestChart (requests : Site d → Finset κ) (N : ℕ) (center : Site d) :
    Finset (Site d × κ) :=
  (latticeCube d N).biUnion fun z =>
    (requests (center + z)).map ⟨fun k => (z, k), fun _ _ h => congrArg Prod.snd h⟩

@[simp] theorem mem_requestChart (requests : Site d → Finset κ) (N : ℕ) (center z : Site d)
    (k : κ) : (z, k) ∈ requestChart requests N center ↔
      z ∈ latticeCube d N ∧ k ∈ requests (center + z) := by
  simp [requestChart, Finset.mem_biUnion, Finset.mem_map]

/-- Chart-relative grid cell occupied by the given site. -/
def requestGridCell (N : ℕ) (origin p : Site d) : Site d :=
  fun i => (p i - origin i) / (N : ℤ)

 def requestGridOrigin (N : ℕ) (origin b : Site d) : Site d :=
  fun i => origin i + (N : ℤ) * b i



 def requestCellChart (requests : Site d → Finset κ) (N : ℕ) (B : HalfOpenLatticeBox d)
    (b : Site d) : Finset (Site d × κ) := by
  classical
  let c := requestGridOrigin N B.lower b
  exact (requestChart requests N c).filter (fun a => c + a.1 ∈ B.cells ∧
    ∀ i, 0 ≤ a.1 i ∧ a.1 i < (N : ℤ))

 def requestOrderKey (a : Site d × κ) : Lex (Lex (Site d) × κ) :=
  toLex (toLex a.1, a.2)



 def requestRank (S : Finset (Site d × κ)) (a : Site d × κ) : ℕ :=
  (S.filter fun b => requestOrderKey b < requestOrderKey a).card





/-- Color a descriptor at `p` by its local grid coordinates and within-cell rank. -/
def requestConflictColor (requests : Site d → Finset κ) (N : ℕ)
    (B : HalfOpenLatticeBox d) (p : Site d) (k : κ) : Site d × ℕ :=
  let b := requestGridCell N B.lower p
  let c := requestGridOrigin N B.lower b
  (b, requestRank (requestCellChart requests N B b) (p - c, k))



/-- The orbitwise palette is independent of the lattice scale. -/
def requestConflictPalette (d L K : ℕ) : Finset (Site d × ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Ico (0 : ℤ) (2 * (L : ℤ)))).product (Finset.range K)















 def auxiliaryInterval (s lo hi p : ℤ) : ℤ × ℤ :=
  let n := (hi - lo) / s
  let k := min ((p - lo) / s) (n - 1)
  let a := lo + s * k
  (a, if k = n - 1 then hi else a + s)





 def subdivideAuxiliaryBox (s : ℕ) (B : HalfOpenLatticeBox d) (p : Site d) :
    HalfOpenLatticeBox d :=
  ⟨fun i => (auxiliaryInterval s (B.lower i) (B.upper i) (p i)).1,
    fun i => (auxiliaryInterval s (B.lower i) (B.upper i) (p i)).2⟩





end

end ContinuousRectangleTilings


