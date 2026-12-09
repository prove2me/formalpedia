-- Prove2me | Definitions.hex_5a.hex_50.Def_QuasiKernelBoundsCore
-- name    : QuasiKernelBoundsCore
-- status  : Definition
-- author  : @username
-- created : 2026-12-09T01:35:04.027836+00:00
-- url     : https://prove2.me/theorems/5a50dfd2-70a8-50be-85e4-5f2dc926b925
-- title:
--   Outward quasi-kernels and the iterated logarithm
-- statement:
--   Closed out-neighborhoods, outward quasi-kernels, source-free and oriented digraphs, induced acyclic sets, eligible vertices, and the factor $\ell(t)=1+\log_2^*(\max\{1,t\})$.
-- source:
--   Iterated-logarithm improvements for small and large quasi-kernels, supplied manuscript dated December 9, 2026, Sections 1–2

import Definitions.hex_ac.hex_2b.Def_BorelGraphMissionCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Archimedean

set_option autoImplicit false

namespace QuasiKernelBounds

open BorelGraphMission

universe u

/-- The set itself together with every head of an arc from the set. -/
noncomputable def closedOut {V : Type u} [Fintype V] (D : Digraph V)
    (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun y => y ∈ S ∨ ∃ x ∈ S, D.Arc x y

/-- An independent set from which every vertex is reachable in at most two steps. -/
def OutwardQuasiKernel {V : Type u} [Fintype V] (D : Digraph V) (Q : Finset V) : Prop :=
  D.IsIndependent (Q : Set V) ∧ ∀ y : V, y ∈ closedOut D (closedOut D Q)

/-- Every vertex is the head of an arc. -/
def SourceFree {V : Type u} (D : Digraph V) : Prop :=
  ∀ y : V, ∃ x : V, D.Arc x y

/-- An oriented graph is a loopless digraph without a pair of opposite arcs. -/
def IsOriented {V : Type u} (D : Digraph V) : Prop :=
  ∀ ⦃x y : V⦄, D.Arc x y → ¬ D.Arc y x

/-- An acyclic induced subgraph has a topological numbering. -/
def InducedAcyclic {V : Type u} (D : Digraph V) (S : Finset V) : Prop :=
  ∃ rank : V → ℕ, ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → D.Arc x y → rank x < rank y

/-- The out-neighbors of a vertex that belong to a specified set. -/
noncomputable def outNeighborsWithin {V : Type u} (D : Digraph V)
    (S : Finset V) (x : V) : Finset V := by
  classical
  exact S.filter (D.Arc x)

/-- The vertex belongs to at least one outward quasi-kernel. -/
def Eligible {V : Type u} [Fintype V] (D : Digraph V) (x : V) : Prop :=
  ∃ Q : Finset V, OutwardQuasiKernel D Q ∧ x ∈ Q

/-- The largest argument whose base-two iterated logarithm takes at most k steps. -/
def powTower : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ powTower k

private theorem powTower_ge_succ (k : ℕ) : k + 1 ≤ powTower k := by
  induction k with
  | zero => decide
  | succ k ih =>
    exact (Nat.succ_le_succ ih).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)

private theorem exists_powTower_ge (n : ℕ) : ∃ k : ℕ, n ≤ powTower k :=
  ⟨n, (Nat.le_succ n).trans (powTower_ge_succ n)⟩

/-- One plus the base-two iterated logarithm of the argument clamped to one.
The least tower height uses a ceiling because the tower values are integers. -/
noncomputable def iterLogFactor (t : ℝ) : ℕ :=
  1 + Nat.find (exists_powTower_ge ⌈max 1 t⌉₊)

end QuasiKernelBounds


