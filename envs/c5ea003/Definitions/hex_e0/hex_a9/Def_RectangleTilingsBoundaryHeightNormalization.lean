-- Prove2me | Definitions.hex_e0.hex_a9.Def_RectangleTilingsBoundaryHeightNormalization
-- name    : RectangleTilingsBoundaryHeightNormalization
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:40:46.993884+00:00
-- url     : https://prove2.me/theorems/e0a92eea-9895-5d78-9eeb-c24a648a55ba
-- title:
--   RectangleTilingsBoundaryHeightNormalization

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Definitions.hex_f3.hex_9a.Def_RectangleTilingsMultiDenseTransferChain
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Use positive bounded height representatives without moving anchors. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

open TypedParticle SparseDetours

/-- The normalized representative is positive even in residue zero. -/
def phaseHeight (M : ℕ+) (height : ℕ) : ℕ := (M : ℕ) + height % (M : ℕ)

theorem phaseHeight_bounds (M : ℕ+) (height : ℕ) :
    (M : ℕ) ≤ phaseHeight M height ∧ phaseHeight M height < 2 * (M : ℕ) := by
  have h := Nat.mod_lt height M.pos
  unfold phaseHeight
  omega

theorem phaseHeight_modEq (M : ℕ+) (height : ℕ) :
    height ≡ phaseHeight M height [MOD (M : ℕ)] := by
  show height % (M : ℕ) = ((M : ℕ) + height % (M : ℕ)) % (M : ℕ)
  simp

/-- Replace the height at every real anchor by its positive phase
representative. The same macro footprints remain in the same places. -/
def Boundary.normalizeHeights {a : ℕ} (S : Boundary a) (M : ℕ+) : Boundary a where
  anchors := S.anchors
  height p := phaseHeight M (S.height p)
  disjoint := S.disjoint

theorem Boundary.phaseMatched_normalizeHeights {a : ℕ} (S : Boundary a) (M : ℕ+) :
    PhaseMatched (M : ℕ) S (S.normalizeHeights M) :=
  ⟨rfl, fun p _ => phaseHeight_modEq M (S.height p)⟩







/-- Combining the same local carrier layouts preserves all phase
matches. Each anchor is read back in its actual local packet. -/
theorem familyBoundary_phaseMatched {ι : Type*} {a M : ℕ} (I : Finset ι)
    {packet next : ι → Boundary a} {S T : Boundary a}
    (hS : MultiDenseTransferChain.IsFamilyBoundary I packet S)
    (hT : MultiDenseTransferChain.IsFamilyBoundary I next T)
    (hPhase : ∀ p ∈ I, PhaseMatched M (packet p) (next p)) :
    PhaseMatched M S T := by
  classical
  have hAnchor : S.anchors = T.anchors := by
    rw [hS.anchors, hT.anchors]
    exact Finset.biUnion_congr rfl (fun p hp => (hPhase p hp).1)
  refine ⟨hAnchor, ?_⟩
  intro x hx
  obtain ⟨p, hp, hx'⟩ := Finset.mem_biUnion.mp (hS.anchors ▸ hx)
  have hx'' : x ∈ (next p).anchors := (hPhase p hp).1 ▸ hx'
  rw [hS.height p hp x hx', hT.height p hp x hx'']
  exact (hPhase p hp).2 x hx'

end ContinuousRectangleTilings.ParticleBoundaryStages


