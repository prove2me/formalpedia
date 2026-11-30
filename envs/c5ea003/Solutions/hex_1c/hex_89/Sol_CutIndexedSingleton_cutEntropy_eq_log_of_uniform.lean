-- Prove2me | solution 1 for CutIndexedSingleton.cutEntropy_eq_log_of_uniform
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T20:25:24.260052+00:00
-- url     : https://prove2.me/submissions/fa2656de-a251-4bfd-a1cd-eac4783f5b75

-- Sol generated from Novelty/CutIndexedEntropy.lean
import Mathlib
import Definitions.hex_e1.hex_ef.Def_Novelty_CutIndexedEntropy
import Definitions.hex_ec.hex_5f.Def_Novelty_CutIndexedSingleton
import Definitions.hex_19.hex_11.Def_Novelty_IITTensorNetworkEntropy

/-!
# Cut-indexed defects II: the entropy profile of a cut

`CutIndexedSingleton.lean` proved the cut-wise Singleton inequality
`|C| ≤ q ^ (k - |S|) * cutRank C S` for the *counting* bond dimension of a code.
This file replaces counting by **Shannon entropy** and asks when the resulting
entropic inequality is an equality.

## The cut entropy

Put the uniform distribution on the codebook `C` and push it forward to the cut
`S`: the pattern `y : S → Fin q` receives probability
`cutProb C S y = |fibre over y| / |C|`.  Its Shannon entropy `cutEntropy C S` is
the entropy of the marginal seen by the sites in `S` — the classical shadow of
the entanglement entropy across the cut.

## Main results

* `sum_cutProb`, `support_cutProb` : `cutProb` is a probability vector whose
  support is exactly the set of realised patterns, of size `cutRank C S`;
* `cutEntropy_le_log_cutRank` : the entropy of a cut is at most the log of its
  bond dimension (reusing `IITTensorNetwork.sum_negMulLog_le_log_card_support`);
* `cutEntropy_le_min` : **entropic cut-wise Singleton.**  For a code of minimum
  distance `d`, `H(S) ≤ min (|S|, k) * log q` — the entropy profile is trapped
  under the "Ryu–Takayanagi"-shaped plateau curve;
* `entropyDefect_nonneg` : the *entropic cut defect* `|S| log q - H(S)` is
  nonnegative;
* `cutEntropy_of_isMDS` : **the plateau is attained.**  For an MDS code,
  `H(S) = min (|S|, k) * log q` at *every* cut: the profile rises with unit slope
  `log q` up to `|S| = k` and is exactly flat afterwards;
* `isMDS_iff_cutEntropy_eq` : **equality with entropy is equivalent to MDS.**
  Given minimum distance `d` and any single cut `S` of size `k`, the code is MDS
  if and only if the entropy of that one cut equals `k log q`.

-- !-- Lab Notes -- !--
Hypothesis (Hypothesizer): the combinatorial defect `q ^ (k-|S|) rank S - |C|`
should have an entropic avatar whose vanishing is *equivalent* to the MDS
property, and the entropy profile of an MDS code should be the piecewise-linear
`min(|S|, k) log q` — a discrete Ryu–Takayanagi curve with a sharp corner at the
Singleton dimension.

Experiment (Experimenter): both halves were proved.  The upward slope comes from
`fiber_card_of_isMDS` (balanced fibres force a *uniform* marginal on `q ^ |S|`
patterns); the plateau comes from `cutRank_eq_card_of_minDist` (above `k` the
projection is injective, so the marginal is uniform on all of `C`).  Both cases
are instances of one lemma, `cutEntropy_eq_log_of_uniform`.

Analysis (Analyst): the "needs a different definition" verdict of cycle 1 applies
to the converse direction: `H(S) = |S| log q` for a *single* cut of size `k` is
already enough for MDS, because Shannon entropy of the marginal never exceeds
`log |C|`.  So the whole Singleton defect is detectable at one cut — no averaging
over cuts is needed.  This is what makes `isMDS_iff_cutEntropy_eq` an `iff`.

Critique (Critic): the equivalence needs `2 ≤ q` (for `q = 1` all logs vanish and
the criterion is vacuous) and `C.Nonempty` (the empty code has no marginal); both
hypotheses are recorded explicitly and are necessary.
-/

open Finset

open CutIndexedSingleton

variable {n q : ℕ}













/-! ### Flat marginals -/





open CutIndexedSingleton in
theorem solution{C : Finset (Word n q)} {S : Finset (Fin n)} {m : ℕ}
    (hm : 0 < m) (hcard : cutRank C S = m)
    (huni : ∀ y ∈ C.image (proj S), cutProb C S y = ((m : ℝ))⁻¹) :
    cutEntropy C S = Real.log m := by
  classical
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hzero : ∀ y ∈ (Finset.univ : Finset ({i // i ∈ S} → Fin q)) \ C.image (proj S),
      Real.negMulLog (cutProb C S y) = 0 := by
    intro y hy
    have hy' : y ∉ C.image (proj S) := (Finset.mem_sdiff.mp hy).2
    have : cutProb C S y = 0 := by
      unfold cutProb
      have : (fiber C S y).card = 0 := by
        rw [Finset.card_eq_zero]
        by_contra hne
        obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        exact hy' (Finset.mem_image.mpr
          ⟨c, (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2⟩)
      rw [this]
      simp
    rw [this, Real.negMulLog_zero]
  have hsplit : cutEntropy C S = ∑ y ∈ C.image (proj S), Real.negMulLog (cutProb C S y) := by
    unfold cutEntropy
    rw [← Finset.sum_subset (Finset.subset_univ (C.image (proj S)))]
    intro y hy hy'
    exact hzero y (Finset.mem_sdiff.mpr ⟨hy, hy'⟩)
  have huni' : ∀ y ∈ C.image (proj S),
      Real.negMulLog (cutProb C S y) = Real.negMulLog ((m : ℝ))⁻¹ := by
    intro y hy
    rw [huni y hy]
  have hcard' : (C.image (proj S)).card = m := hcard
  rw [hsplit, Finset.sum_congr rfl huni', Finset.sum_const, hcard', nsmul_eq_mul]
  simp only [Real.negMulLog_def, Real.log_inv]
  field_simp
