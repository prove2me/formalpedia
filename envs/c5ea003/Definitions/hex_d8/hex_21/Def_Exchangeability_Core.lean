-- Prove2me | Definitions.hex_d8.hex_21.Def_Exchangeability_Core
-- name    : Exchangeability_Core
-- status  : Definition
-- author  : @timmy
-- created : 2026-12-01T15:54:24.905088+00:00
-- url     : https://prove2.me/theorems/d821267c-536c-5ee7-bcb9-a5992c2e4f17
-- title:
--   BDD library: Exchangeability Core
-- statement:
--   Core definitions and structural lemmas of the binary decision diagram library (`Exchangeability_Core`), machine-checked in Lean 4 against Mathlib. See the linked source module.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Tactic.Measurability
import Definitions.hex_66.hex_ca.Def_Exchangeability_Contractability
import Definitions.hex_aa.hex_77.Def_Exchangeability_Probability_InfiniteProduct
import Definitions.hex_79.hex_90.Def_Exchangeability_Util_StrictMono

set_option autoImplicit true

namespace BigOperators
end BigOperators
namespace Equiv
end Equiv
namespace MeasureTheory
end MeasureTheory
namespace Set
end Set
/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Exchangeability and Full Exchangeability

This file proves that **exchangeability** (invariance under finite permutations)
and **full exchangeability** (invariance under all permutations of ℕ) are
equivalent for probability measures on sequence spaces.

## Main results

* `exchangeable_iff_fullyExchangeable`: For a probability measure and a
  measurable stochastic process, exchangeability is equivalent to full
  exchangeability.
* `measure_eq_of_fin_marginals_eq`: Two finite measures on `ℕ → α` that agree
  on all finite-dimensional marginals are equal.

## Technical approach

The proof uses the **π-system uniqueness theorem** for finite measures rather than
directly invoking Kolmogorov extension or Ionescu-Tulcea. While mathlib provides
these powerful tools (`Measure.infinitePi` for Kolmogorov extension and
`ProbabilityTheory.Kernel.traj` for Ionescu-Tulcea), applying them here would
require first constructing the measure from exchangeability data, which is
circular when proving that finite exchangeability implies full exchangeability.

Instead, we use a **uniqueness-based approach**:

1. Cylinder sets determined by initial segments form a π-system that generates
   the product σ-algebra on `ℕ → α`.
2. Two measures with matching finite marginals must be equal (by π-system
   uniqueness, `Measure.ext_of_generate_finite`).
3. Any infinite permutation can be approximated by a finite permutation on a
   sufficiently large initial segment, allowing us to transfer exchangeability
   to full exchangeability via the uniqueness result.

This approach directly proves the equivalence without requiring measure
construction machinery.
-/

noncomputable section

open scoped BigOperators

open Equiv MeasureTheory Set

namespace Exchangeability

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-!
## π-system of prefix cylinders

A **prefix cylinder** is a measurable subset of `ℕ → α` determined by the first
`n` coordinates. Formally, it is the preimage of a measurable set under the
projection to `Fin n → α`.

**Key properties:**
* Prefix cylinders form a π-system (closed under finite intersections).
* They generate the product σ-algebra on `ℕ → α`.
* This allows us to apply the π-system uniqueness theorem: two finite measures
  that agree on all prefix cylinders must be equal.
-/

/-- Projection to the first `n` coordinates. -/
def prefixProj (α : Type*) (n : ℕ) (x : ℕ → α) : Fin n → α :=
  fun i => x i



@[fun_prop]
lemma measurable_prefixProj {n : ℕ} :
    Measurable (prefixProj (α:=α) n) := by
  unfold prefixProj; fun_prop











section Extend

variable {m n : ℕ}

/--
Restrict a finite tuple to its first `m` coordinates.

Given a function `x : Fin n → α` and a proof that `m ≤ n`, returns the
restriction to `Fin m → α`.
-/
private def takePrefix (hmn : m ≤ n) (x : Fin n → α) : Fin m → α :=
  fun i => x (Fin.castLE hmn i)







end Extend

section Measurable



@[fun_prop]
private lemma takePrefix_measurable {m n : ℕ} (hmn : m ≤ n) :
    Measurable (takePrefix (α:=α) hmn) := by
  unfold takePrefix; fun_prop

















end Measurable

/-!
## Exchangeability versus full exchangeability

This section proves that exchangeability (invariance under finite permutations)
implies full exchangeability (invariance under all permutations of ℕ) for
probability measures.

**Strategy:** Given an arbitrary permutation π of ℕ and a finite index n, we
construct a finite permutation that agrees with π on the first n coordinates.
Exchangeability ensures the finite marginals match, and by the previous
uniqueness result, the full measures are equal.
-/

section Probability



/--
Reindex a sequence by applying a permutation to the indices.

Given a permutation `π` of ℕ and a sequence `x : ℕ → α`, returns the sequence
`i ↦ x (π i)`.
-/
def reindex (π : Equiv.Perm ℕ) (x : ℕ → α) : ℕ → α := fun i => x (π i)



@[fun_prop]
lemma measurable_reindex {π : Equiv.Perm ℕ} :
    Measurable (reindex (α:=α) π) := by
  unfold reindex; fun_prop

/--
The path law (or joint distribution) of a stochastic process.

Given a measure `μ` on `Ω` and a process `X : ℕ → Ω → α`, the path law is the
pushforward measure on `ℕ → α` obtained by mapping each `ω` to its sample path
`i ↦ X i ω`.
-/
def pathLaw (μ : Measure Ω) (X : ℕ → Ω → α) : Measure (ℕ → α) :=
  Measure.map (fun ω => fun i => X i ω) μ



private lemma pathLaw_map_prefix_perm (μ : Measure Ω) (X : ℕ → Ω → α)
    (hX : ∀ i, Measurable (X i)) (π : Equiv.Perm ℕ) (n : ℕ) :
    Measure.map (prefixProj (α:=α) n)
        (Measure.map (reindex (α:=α) π) (pathLaw (α:=α) μ X)) =
      Measure.map (fun ω => fun i : Fin n => X (π i) ω) μ := by
  classical
  have hreindex :
      Measurable fun x : ℕ → α => reindex (α:=α) π x := measurable_reindex (α:=α) (π:=π)
  calc
    Measure.map (prefixProj (α:=α) n)
        (Measure.map (reindex (α:=α) π) (pathLaw (α:=α) μ X))
      = Measure.map (prefixProj (α:=α) n ∘ reindex (α:=α) π) (pathLaw (α:=α) μ X) := by
        rw [Measure.map_map (measurable_prefixProj (α:=α) (n:=n)) hreindex]
    _ = Measure.map (prefixProj (α:=α) n ∘ reindex (α:=α) π)
        (Measure.map (fun ω => fun i : ℕ => X i ω) μ) := by rw [pathLaw]
    _ = Measure.map ((prefixProj (α:=α) n ∘ reindex (α:=α) π) ∘ fun ω => fun i : ℕ => X i ω) μ := Measure.map_map ((measurable_prefixProj (α:=α) (n:=n)).comp hreindex) (by fun_prop)
    _ = Measure.map (fun ω => fun i : Fin n => X (π i) ω) μ := rfl

/--
Full exchangeability is equivalent to invariance of the path law.

A process is fully exchangeable if and only if its path law is invariant under
all permutations of the index set ℕ. This provides a measure-theoretic
characterization of full exchangeability.
-/
lemma fullyExchangeable_iff_pathLaw_invariant {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : ∀ i, Measurable (X i)) :
    FullyExchangeable μ X ↔
      ∀ π, Measure.map (reindex (α:=α) π) (pathLaw (α:=α) μ X)
        = pathLaw (α:=α) μ X := by
  classical
  simp only [pathLaw]
  constructor
  · intro hFull π
    rw [Measure.map_map (measurable_reindex (α:=α) (π:=π))
      (by fun_prop)]
    exact hFull π
  · intro hPath π
    have := hPath π
    rwa [Measure.map_map (measurable_reindex (α:=α) (π:=π))
      (by fun_prop)] at this

/-!
### Auxiliary combinatorics: approximating infinite permutations

To prove that exchangeability implies full exchangeability, we need to show that
any infinite permutation π of ℕ can be approximated by a finite permutation on
a sufficiently large initial segment.

The key construction: given π and n, we find a bound `m = permBound π n` such
that both `{0,...,n-1}` and `{π(0),...,π(n-1)}` lie in `{0,...,m-1}`. Then we
extend π to a permutation of `Fin m` by choosing an arbitrary permutation on the
remaining indices.
-/

section Approximation

variable (π : Equiv.Perm ℕ) (n : ℕ)

/--
A finite bound containing both `{0,...,n-1}` and `{π(0),...,π(n-1)}`.

This is the maximum of `n` and the supremum of `π(i) + 1` for `i < n`.
-/
 def permBound : ℕ :=
  max n ((Finset.range n).sup fun i : ℕ => π i + 1)

private lemma le_permBound : n ≤ permBound π n := le_max_left _ _

private lemma lt_permBound_of_lt {i : ℕ} (hi : i < n) :
    π i < permBound π n := by
  classical
  have h_mem : i ∈ Finset.range n := by simp [hi]
  have hsup : π i + 1 ≤ (Finset.range n).sup fun j => π j + 1 := by
    apply Finset.le_sup (f := fun j => π j + 1) h_mem
  have : π i < (Finset.range n).sup fun j => π j + 1 :=
    lt_of_lt_of_le (Nat.lt_succ_self _) hsup
  exact lt_of_lt_of_le this (Nat.le_max_right _ _)

private lemma lt_permBound_fin {i : Fin n} :
    π i < permBound π n := lt_permBound_of_lt (π:=π) (n:=n) i.isLt

/-- Existence of a permutation of `Fin (permBound π n)` that agrees with `π` on
`{0,...,n-1}`. The witness is extracted as `approxPerm` below via `Classical.choose`. -/
private theorem exists_approxPerm :
    ∃ σ : Equiv.Perm (Fin (permBound π n)), ∀ i : Fin n,
      σ (Fin.castLE (le_permBound (π:=π) (n:=n)) i)
        = ⟨π i, lt_permBound_fin (π:=π) (n:=n) (i:=i)⟩ :=
  Equiv.Perm.exists_extending_pair
    (f := Fin.castLE (le_permBound (π:=π) (n:=n)))
    (g := fun i => ⟨π i, lt_permBound_fin (π:=π) (n:=n) (i:=i)⟩)
    (Fin.castLE_injective _)
    (fun _ _ hij => Fin.ext (π.injective (Fin.mk.inj hij)))

/--
A finite permutation of `Fin (permBound π n)` that agrees with `π` on `{0,...,n-1}`.

This extends the restriction of π to an equivalence on the finite type
`Fin (permBound π n)` by choosing an arbitrary permutation on the indices
outside the range of π restricted to `{0,...,n-1}`.
-/
 def approxPerm : Equiv.Perm (Fin (permBound π n)) :=
  Classical.choose (exists_approxPerm (π:=π) (n:=n))

private lemma approxPerm_apply_cast {i : Fin n} :
    approxPerm (π:=π) (n:=n)
        (Fin.castLE (le_permBound (π:=π) (n:=n)) i)
      = ⟨π i, lt_permBound_fin (π:=π) (n:=n) (i:=i)⟩ :=
  Classical.choose_spec (exists_approxPerm (π:=π) (n:=n)) i

@[simp]
private lemma approxPerm_apply_cast_coe {i : Fin n} :
    ((approxPerm (π:=π) (n:=n)
        (Fin.castLE (le_permBound (π:=π) (n:=n)) i)) : ℕ) = π i := by
  classical
  have := congrArg (fun x : Fin (permBound π n) => (x : ℕ))
    (approxPerm_apply_cast (π:=π) (n:=n) (i:=i))
  simpa using this

end Approximation

/--
Exchangeability implies invariance of all finite marginals under arbitrary permutations.

If a process `X` is exchangeable (invariant under finite permutations), then
each finite marginal is invariant under *any* permutation of ℕ, not just finite
ones. This is the key step in proving exchangeability implies full exchangeability.

**Proof idea:** Given an arbitrary permutation π and dimension n, construct a
finite permutation that agrees with π on the first n coordinates using
`approxPerm`. Exchangeability ensures this finite permutation preserves the
n-dimensional marginal, hence so does π.
-/
private lemma marginals_perm_eq {μ : Measure Ω} (X : ℕ → Ω → α)
    (hX : ∀ i, Measurable (X i)) (hμ : Exchangeable μ X)
    (π : Equiv.Perm ℕ) (n : ℕ) :
    Measure.map (fun ω => fun i : Fin n => X (π i) ω) μ =
      Measure.map (fun ω => fun i : Fin n => X i ω) μ := by
  classical
  by_cases hn : n = 0
  · subst hn
    congr
    funext ω
    ext i
    exact Fin.elim0 i
  · set m := permBound (π:=π) n with hm_def
    have hm : n ≤ m := le_permBound (π:=π) (n:=n)
    set σ := approxPerm (π:=π) (n:=n) with hσ_def
    have hσ := hμ m σ
    have hX₁ : Measurable fun ω => fun i : Fin m => X i ω := by
      fun_prop
    have hX₂ : Measurable fun ω => fun i : Fin m => X (σ i) ω := by
      fun_prop
    have hproj : Measurable (takePrefix (α:=α) hm) := takePrefix_measurable (α:=α) hm
    have hmap₁ :=
      Measure.map_map (μ:=μ)
        (f:=fun ω => fun i : Fin m => X (σ i) ω)
        (g:=takePrefix (α:=α) hm) hproj hX₂
    have hmap₂ :=
      Measure.map_map (μ:=μ)
        (f:=fun ω => fun i : Fin m => X i ω)
        (g:=takePrefix (α:=α) hm) hproj hX₁
    have hσ' := congrArg (fun ν => Measure.map (takePrefix (α:=α) hm) ν) hσ
    have hσ'' :
        Measure.map ((takePrefix (α:=α) hm) ∘ fun ω => fun i : Fin m => X (σ i) ω) μ =
          Measure.map ((takePrefix (α:=α) hm) ∘ fun ω => fun i : Fin m => X i ω) μ := by
      rw [← hmap₁, ← hmap₂]
      exact hσ'
    have hcomp₁ :
        ((takePrefix (α:=α) hm) ∘ fun ω => fun i : Fin m => X (σ i) ω)
          = fun ω => fun i : Fin n => X (π i) ω := by
      funext ω i
      simp [Function.comp, takePrefix, hσ_def,
        approxPerm_apply_cast_coe (π:=π) (n:=n) (i:=i)]
    have hcomp₂ :
        ((takePrefix (α:=α) hm) ∘ fun ω => fun i : Fin m => X i ω)
          = fun ω => fun i : Fin n => X i ω := by
      funext ω i
      simp [Function.comp, takePrefix]
    simpa [Function.comp, hcomp₁, hcomp₂] using hσ''



-- The path law of a reindexed sequence equals reindexing the path law.




end Probability

end Exchangeability


