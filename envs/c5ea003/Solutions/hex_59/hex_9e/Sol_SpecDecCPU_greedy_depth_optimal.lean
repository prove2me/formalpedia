-- Prove2me | solution 1 for SpecDecCPU.greedy_depth_optimal
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-09T01:58:55.747853+00:00
-- url     : https://prove2.me/submissions/875251b7-23ab-4594-b6e5-50226ddc89e9

-- Sol generated from Shared/SpeculativeDecodingDepthUnimodality.lean
import Mathlib
import Definitions.hex_73.hex_81.Def_Shared_SpeculativeDecodingCostDominance
import Definitions.hex_76.hex_63.Def_Shared_SpeculativeDecodingDepthUnimodality
import Theorems.hex_5f.hex_c1.Thm_SpecDecCPU_blockCost_pos
import Theorems.hex_5c.hex_a3.Thm_SpecDecCPU_genSpeedup_succ_lt_iff

/-!
# Unimodality of throughput in draft depth, and the validity of greedy depth tuning

Cycle 2 of the NET-91 thread.  Cycle 1
(`Shared.SpeculativeDecodingCostDominance`) established *draft-cost dominance* and the
fact that the "deepening pays" frontier is monotone in acceptance.  It left open the
question a practitioner actually faces: the experiment tuned depth on the grid
`{2, 4, 8}` and found different winners per domain — but is a *local* search over depth
guaranteed to find the *global* optimum, or can throughput have several humps, so that
the observed prose collapse past `d = 4` hides a later revival?

The answer here is a genuine structure theorem: **for any yield with nonincreasing
increments over an affine cost, throughput in depth is unimodal**.  Once one extra draft
step fails to pay, no deeper step ever pays again (`decline_propagates`,
`decline_persists`), so hill-climbing from `d = 0` and stopping at the first
non-improving step returns a global optimum (`greedy_depth_optimal`).  Concavity of the
yield is exactly what the i.i.d. model supplies — its increments are `a ^ (d+1)` — and it
is also the qualitative property any position-dependent acceptance profile with
nonincreasing per-position acceptance enjoys.  So the *grid* `{2, 4, 8}` used in NET-91
cannot have missed a second hump: the measured collapse is terminal.

Instantiated at the measured 0.5B-draft cost `c = 0.118`, the model's optimal depths are

  prose (`a = 0.477`) : `d* = 2`   (`prose_optimal_depth_two`)
  code  (`a = 0.630`) : `d* = 3`   (`code_optimal_depth_three`)

a strict, provable domain split (`optimal_depth_domain_split`): at exactly the same
depth-3 decision the two domains disagree, so no single static depth is optimal for both.

-- !-- Lab Notes -- !--
Hypothesizer (cycle 2, 5 conjectures):
 (C1) [BOLD] Throughput is unimodal in depth for every concave yield: the depth landscape
      has no second hump, so greedy tuning is exact.
 (C2) The i.i.d. yield is concave, hence C1 applies to cycle 1's model verbatim.
 (C3) The model's optimal depths for the measured prose and code acceptances differ, and
      the difference is exhibited by a single decision (`d = 2 → 3`).
 (C4) Concavity is *necessary* in the sense that an affine yield (cycle 1's mean-yield
      reading) has no interior optimum at all — already proved in cycle 1.
 (C5) Unimodality plus cycle 1's monotone frontier gives a monotone optimal-depth
      selector: higher acceptance never lowers the greedy stopping depth.

Experimenter: C1–C3 and C5 are formalised below with zero sorries; C4 is
`SpecDecCPU.affine_ratio_mono` / `affine_ratio_anti` from cycle 1.

Analyst: the proof of C1 is a two-line marginal-cost computation once the comparison is
put in cross-multiplied form: `speedup (d+1) < speedup d` is *equivalent* to
`increment d * blockCost c d < c * yield d`, and the left side is nonincreasing while the
right side is nondecreasing in `d`.  The same identity explains why the affine reading has
no interior optimum: there the two sides are, respectively, constant and affine, so they
cross at most once and never re-cross.

Critic: the two numeric optima are corollaries of the general theorem, not standalone
`norm_num` facts — each needs three evaluated comparisons plus `greedy_depth_optimal` to
become a statement quantified over *all* depths.
-/

open SpecDecCPU

open Finset

/-! ## A general concave-yield block model -/




/-- **Unimodality step.**  If the yield has nonincreasing increments, then once deepening
the draft by one step stops paying, the next step does not pay either. -/
theorem decline_propagates {Y : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) {d : ℕ}
    (hconc : Y (d + 2) - Y (d + 1) ≤ Y (d + 1) - Y d)
    (h : genSpeedup Y c (d + 1) < genSpeedup Y c d) :
    genSpeedup Y c (d + 2) < genSpeedup Y c (d + 1) := by
  rw [genSpeedup_succ_lt_iff hc] at h
  rw [genSpeedup_succ_lt_iff hc]
  have hb : 0 < blockCost c d := blockCost_pos hc d
  have hb1 : blockCost c (d + 1) = blockCost c d + c := by
    simp only [blockCost, Nat.cast_add, Nat.cast_one]; ring
  rw [hb1]
  nlinarith

/-- **Unimodality.**  Under nonincreasing yield increments, a single non-improving step at
depth `D` forces every deeper step to be non-improving: throughput has no second hump. -/
theorem decline_persists {Y : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hconc : ∀ n, Y (n + 2) - Y (n + 1) ≤ Y (n + 1) - Y n) {D : ℕ}
    (h : genSpeedup Y c (D + 1) < genSpeedup Y c D) :
    ∀ e ≥ D, genSpeedup Y c (e + 1) < genSpeedup Y c e := by
  intro e he
  induction e, he using Nat.le_induction with
  | base => exact h
  | succ n hn ih => exact decline_propagates hc (hconc n) ih

lemma genSpeedup_le_of_ge {Y : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hconc : ∀ n, Y (n + 2) - Y (n + 1) ≤ Y (n + 1) - Y n) {D : ℕ}
    (h : genSpeedup Y c (D + 1) < genSpeedup Y c D) :
    ∀ e ≥ D, genSpeedup Y c e ≤ genSpeedup Y c D := by
  intro e he
  induction e, he using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
      exact le_trans (le_of_lt (decline_persists hc hconc h n hn)) ih


/-! ## The i.i.d. yield is concave, so the model is unimodal -/




/-! ## The measured domain split in optimal depth -/






open SpecDecCPU in
theorem solution{Y : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hconc : ∀ n, Y (n + 2) - Y (n + 1) ≤ Y (n + 1) - Y n) {D : ℕ}
    (hup : ∀ k < D, genSpeedup Y c k ≤ genSpeedup Y c (k + 1))
    (hstop : genSpeedup Y c (D + 1) < genSpeedup Y c D) :
    ∀ d : ℕ, genSpeedup Y c d ≤ genSpeedup Y c D := by
  intro d
  rcases le_or_gt D d with hd | hd
  · exact genSpeedup_le_of_ge hc hconc hstop d hd
  · -- climb from `d` up to `D`
    have key : ∀ m : ℕ, ∀ k : ℕ, k + m = D → genSpeedup Y c k ≤ genSpeedup Y c D := by
      intro m
      induction m with
      | zero => intro k hk; subst hk; simp
      | succ n ih =>
          intro k hk
          have hkD : k < D := by omega
          exact le_trans (hup k hkD) (ih (k + 1) (by omega))
    exact key (D - d) d (by omega)
