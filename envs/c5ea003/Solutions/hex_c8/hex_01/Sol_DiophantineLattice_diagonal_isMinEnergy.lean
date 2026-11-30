-- Prove2me | solution 1 for DiophantineLattice.diagonal_isMinEnergy
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T21:29:11.624686+00:00
-- url     : https://prove2.me/submissions/de0740a3-5967-4a44-a274-58eaec241743

-- Sol generated from Novelty/DiophantineLatticeTorsionGap.lean
import Mathlib
import Definitions.hex_e3.hex_59.Def_Novelty_DiophantineLatticeShiftedTheta
import Definitions.hex_68.hex_a0.Def_Novelty_DiophantineLatticeSpectralGap
import Definitions.hex_8c.hex_2f.Def_Novelty_DiophantineLatticeTorsionGap

/-!
# Torsion refinement: spectral gaps at `r`-torsion points, and even multiplicities

Cycle 2 of the research thread.  `Novelty/DiophantineLatticeSpectralGap.lean` proved that the
non-homogeneous form `x ↦ Q(x - v/2)` attached to a shortest lattice vector `v` has spectral
gap exactly `λ₁/4`.  Here the `2` is replaced by an arbitrary `r ≥ 2`, i.e. the shift is an
arbitrary `r`-torsion point of `(L ⊗ ℚ)/L` of the special shape `v/r`:

* `torsion_gap_ge` : if `v ∉ rL` then `Q(v/r - m) ≥ λ₁/r²` for every lattice point `m`;
* `frac_shortest_isInhomMin` : for a shortest `v` and `r ≥ 2` the spectral gap at `v/r` is
  *exactly* `λ₁/r²` — the `r = 2` case is the previous cycle's main theorem;
* `torsion_no_integral_solution` : the Diophantine corollary, `Q(x - v/r) = c` is unsolvable
  in integers for `c < λ₁/r²`.

A second, independent structural theorem concerns *multiplicities* rather than sizes: the
antipodal involution `m ↦ v - m` acts freely on the solution set of `Q(x - v/2) = c`, hence

* `halfPt_multiplicity_even` : every coefficient of the theta series of the non-homogeneous
  form at a half shortest vector is **even**.

Finally the diagonal case is worked out completely: `diagonal_isMinEnergy` computes `λ₁` and
`diagonal_covering_radius_least` / `diagonal_covering_le` compute the covering radius² as
`(Σ aᵢ)/4`, so that the ratio covering/packing is `(Σ aᵢ)/(min aᵢ)`, unbounded.

-- !-- Lab Notes -- !--
Hypothesis (Hypothesizer): the factor `1/4` of cycle 1 is the `r = 2` shadow of a general
`1/r²` law indexed by the torsion order of the shift; moreover multiplicities in the shifted
theta series should always be even.
Experiment (Experimenter): the halving identity `Q(v/r - m) = Q(v - rm)/r²` and the
obstruction `v ∈ rL ⇒ Q(v) = r²Q(v/r) ≥ r²λ₁ > λ₁` both survive verbatim for every `r ≥ 2`;
the involution `m ↦ v - m` is fixed-point free precisely because `v ∉ 2L`, which is the *same*
obstruction.  So one lemma (`sub_two_smul_ne_zero` and its `r`-analogue) drives both results.
Analysis (Analyst): the two cycle-1 phenomena are thus explained by a single structural fact —
a shortest vector is primitive modulo `r` for every `r ≥ 2`.  What genuinely fails to
generalise is the involution: for `r ≥ 3` the map `m ↦ v - m` is not a symmetry of the shifted
form, so "even multiplicity" is special to `2`-torsion (it becomes "divisible by the order of
the stabiliser-free symmetry group" in general — see FUTURE_DIRECTIONS).
Critique (Critic): `halfPt_multiplicity_even` is stated for an arbitrary `Finset` enumerating
the solutions, so it is not vacuous for `S = ∅` only; `frac_shortest_isInhomMin` includes the
attainment clause, so it is an identity, not a one-sided bound.
Synthesis (PI): spectral gap `λ₁/r²` at `r`-torsion shifts, even theta coefficients at
`2`-torsion shifts, and an exact covering radius `(Σaᵢ)/4` in the diagonal case.
-/

open DiophantineLattice

open Finset

variable {n : ℕ}

/-! ## Gaps at `r`-torsion shifts -/







/-! ## Even multiplicities in the shifted theta series -/




/-! ## The diagonal case, computed completely -/

lemma form_diagonal (a x : Fin n → ℚ) :
    form (Matrix.diagonal a) x = ∑ i, a i * (x i) ^ 2 := by
  simp only [form, bil, Matrix.diagonal_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ,
    if_true, sq]
  exact sum_congr rfl fun i _ => by ring







open DiophantineLattice in
theorem solution{a : Fin n → ℚ} (ha : ∀ i, 0 < a i) (i0 : Fin n)
    (hi0 : ∀ i, a i0 ≤ a i) : IsMinEnergy (Matrix.diagonal a) (a i0) := by
  classical
  constructor
  · refine ⟨fun i => if i = i0 then 1 else 0, ?_, ?_⟩
    · intro hcon
      have h0 := congrFun hcon i0
      simp at h0
    · rw [form_diagonal]
      have h1 : ∀ i : Fin n,
          a i * ((emb (fun i => if i = i0 then (1 : ℤ) else 0)) i) ^ 2
            = if i = i0 then a i0 else 0 := by
        intro i; by_cases h : i = i0 <;> simp [emb, h]
      rw [sum_congr rfl fun i _ => h1 i, sum_ite_eq' univ i0 (fun _ => a i0)]
      simp
  · intro m hm
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hm (funext hcon)
    rw [form_diagonal]
    have hterm : a i0 ≤ a i * ((emb m) i) ^ 2 := by
      have hemb : (emb m) i = ((m i : ℚ)) := rfl
      rw [hemb]
      have hone : (1 : ℚ) ≤ ((m i : ℚ)) ^ 2 := by
        have h1 : (1 : ℤ) ≤ (m i) ^ 2 := by rcases lt_or_gt_of_ne hi with h | h <;> nlinarith
        exact_mod_cast h1
      nlinarith [hi0 i, (ha i).le,
        mul_nonneg (ha i).le (by linarith : (0 : ℚ) ≤ ((m i : ℚ)) ^ 2 - 1)]
    refine hterm.trans ?_
    exact single_le_sum (f := fun j => a j * ((emb m) j) ^ 2)
      (fun j _ => mul_nonneg (ha j).le (sq_nonneg _)) (mem_univ i)
