-- Prove2me | solution 1 for UniversalPosets.card_high_side
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T07:23:26.698281+00:00
-- url     : https://prove2.me/submissions/d491eb83-fe17-4a79-8815-d4396fab975b

-- Sol generated from Cryptography/UniversalPosets/ThreePosetBound.lean
import Mathlib
import Definitions.hex_bf.hex_2b.Def_Cryptography_UniversalPosets_ExactSmall
import Definitions.hex_08.hex_d5.Def_Cryptography_UniversalPosets_ThreePosetBound

/-!
# A three-poset overlap bound: `U(n) ≥ 3n - ⌈n/2⌉ - 3`

`ExactSmall.lean` proved `2n - 1 ≤ U(n)` by playing the `n`-chain against the
`n`-antichain: two induced copies of posets with no large common induced
subposet cannot overlap much inside a host.  Here the method is pushed to a
*third* poset, the disjoint union of two chains of lengths `⌈n/2⌉` and `⌊n/2⌋`
(`twoChains`), whose common induced subposets with the chain and with the
antichain have at most `⌈n/2⌉` and `2` points respectively.  Bonferroni's
inequality for three sets then gives

`3n - (1 + ⌈n/2⌉ + 2) ≤ U(n)`,

i.e. asymptotically `U(n) ≥ 5n/2 - 3`, which improves `2n - 1` from `n = 6` on
(and agrees with it for `n ≤ 5`, where the earlier bound is already sharp for
`n ≤ 3`).

-- !-- Lab Notes -- !--
Hypothesis (Hypothesizer).  The overlap method is not limited to two posets: any
family `P₁,…,P_k` gives `U(n) ≥ kn - Σ_{i<j} s_{ij}` where `s_{ij}` bounds the
common induced subposets.  The optimisation is a genuine extremal problem; the
first nontrivial instance is `k = 3` with chain, antichain, and two chains.

Experiment (Experimenter).  Numerically, `3n - ⌈n/2⌉ - 3` beats `2n - 1` exactly
for `n ≥ 6` (`n = 6`: `12` versus `11`; `n = 10`: `22` versus `19`); both are
dwarfed by the counting bound `2^{(n-1)/4}` from about `n = 24` on.  Adding a
fourth poset was tested on paper and does *not* help: any fourth `n`-element
poset has a chain or an antichain of size at least `√n`, and its overlaps with
the three posets above already exceed the `n` points it contributes.

Analysis (Analyst).  The method is intrinsically linear: `k` posets contribute
`kn` but a fixed pair contributes an overlap at least `Ω(log n)` by
Dilworth/Erdős–Szekeres, and for large `k` the sum of overlaps dominates.  So no
choice of family can push the overlap method past `O(n log n)`; the exponential
lower bound must come from counting, as it does in `LogBounds.lean`.

Critique (Critic).  The bound is stated with truncated natural subtraction, so it
is vacuously weak for very small `n` and no hypothesis `n ≥ 6` is needed; the
sharper claim (that it *improves* on `2n-1`) is a numerical remark, not a
theorem, and is left to the table above.
-/

open UniversalPosets

open Function

/-! ## Bonferroni for three finsets -/


/-! ## The third poset: two disjoint chains -/






/-! ## The two new overlap bounds -/



/-! ## The three-poset lower bound -/





open UniversalPosets in
theorem solution(n : ℕ) :
    (Finset.univ.filter (fun i : Fin n => ¬ ((i : ℕ) < (n + 1) / 2))).card ≤ (n + 1) / 2 := by
  classical
  have hmaps : Set.MapsTo (fun i : Fin n => (i : ℕ) - (n + 1) / 2)
      ↑(Finset.univ.filter (fun i : Fin n => ¬ ((i : ℕ) < (n + 1) / 2)))
      ↑(Finset.range (n - (n + 1) / 2)) := by
    intro i hi
    rw [Finset.mem_coe, Finset.mem_filter] at hi
    obtain ⟨-, hi2⟩ := hi
    have hi3 : (n + 1) / 2 ≤ (i : ℕ) := Nat.not_lt.1 hi2
    have hlt := i.isLt
    have hgoal : (i : ℕ) - (n + 1) / 2 < n - (n + 1) / 2 := by omega
    exact Finset.mem_coe.2 (Finset.mem_range.2 hgoal)
  have hinj : Set.InjOn (fun i : Fin n => (i : ℕ) - (n + 1) / 2)
      ↑(Finset.univ.filter (fun i : Fin n => ¬ ((i : ℕ) < (n + 1) / 2))) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    obtain ⟨-, ha2⟩ := ha
    obtain ⟨-, hb2⟩ := hb
    have ha3 : (n + 1) / 2 ≤ (a : ℕ) := Nat.not_lt.1 ha2
    have hb3 : (n + 1) / 2 ≤ (b : ℕ) := Nat.not_lt.1 hb2
    simp only at hab
    exact Fin.ext (by omega)
  have hle := Finset.card_le_card_of_injOn _ hmaps hinj
  have hcard : (Finset.range (n - (n + 1) / 2)).card = n - (n + 1) / 2 := Finset.card_range _
  omega
