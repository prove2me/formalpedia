-- Prove2me | Theorems.hex_e8.hex_3f.Thm_MetabelianHyperfinite_twoScaleCovers
-- name    : MetabelianHyperfinite.twoScaleCovers
-- status  : Open
-- author  : @username
-- created : 2026-12-11T06:48:26.268059+00:00
-- url     : https://prove2.me/theorems/e83fcf7c-5883-5c6b-af56-07a7e4140ab1
-- title:
--   Borel covers with two separation parameters
-- statement:
--   Fix $1\le n\le m$ and controlled sets $C,W$ in the inverse image $G_n$ of the $n$th quotient stage. Choose a controlled set $C'\subseteq G_n$ and $k\ge1$ before the tests, domain, and bound functions. For tests $\mathcal P,\mathcal S$ with height-bounded labels in $C,G_m$, respectively, let $U$ be a Borel set where the projected stabilizer code at stage $n$ is at most $m$ and its generators have witnesses in $W$ of height-bounded length. Cover $U$ with $2(1+\mathrm{rk}Q_n)$ $\mathcal P$-separated cell families with height-bounded labels in $C'$ and $k$ $\mathcal S$-separated cell families with height-bounded labels in $G_m$. Every cell is contained in $U$.
-- source:
--   Hyperfiniteness of Borel actions of countable metabelian groups, supplied manuscript, December 11, 2026, SHA-256 57874532bb3baebb633302b9c9bb2a66fa75e867bc9d7c5650082c03001b2188, Proposition 5.1

import Definitions.hex_21.hex_d6.Def_MetabelianCovers

set_option autoImplicit false

namespace MetabelianHyperfinite

theorem twoScaleCovers (G X : Type*) [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X]
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] [IsMulCommutative (G ⧸ A)]
    (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) (C W : Set G)
    (hC : Controlled A (Q.ambient n) C) (hW : Controlled A (Q.ambient n) W) :
    ∃ C' : Set G, Controlled A (Q.ambient n) C' ∧
      ∃ k : ℕ, 1 ≤ k ∧
        ∀ (P S : X → X → Prop) (U : Set X),
          IsTest (G := G) P → IsTest (G := G) S → MeasurableSet U →
          HasBoundedLabels L (Q.height L m) C P →
          HasBoundedLabels L (Q.height L m) (Q.ambient m : Set G) S →
          (∃ b : ℕ → ℕ, Monotone b ∧ ∀ x ∈ U,
            Q.code n (Q.projectedStabilizer n x) ≤ m ∧
            Q.HasWitness L n W x (b (Q.height L m x))) →
          ∃ (first : Fin (2 * (1 + abelianRank (Q.stage n))) → CellFamily G X)
            (auxiliary : Fin k → CellFamily G X),
            (∀ i, (first i).support ⊆ U ∧ (first i).Separated P ∧
              HasBoundedLabels L (Q.height L m) C' (first i).rel) ∧
            (∀ j, (auxiliary j).support ⊆ U ∧ (auxiliary j).Separated S ∧
              HasBoundedLabels L (Q.height L m) (Q.ambient m : Set G) (auxiliary j).rel) ∧
            ∀ x ∈ U, (∃ i, x ∈ (first i).support) ∨ ∃ j, x ∈ (auxiliary j).support := by
  sorry

end MetabelianHyperfinite
