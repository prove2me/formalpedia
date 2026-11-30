-- Prove2me | solution 1 for EOSWidthRamp.hyperplane_failProb
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T11:13:27.927911+00:00
-- url     : https://prove2.me/submissions/ddfa3372-99ac-4b8c-8fb4-69a108ba339e

-- Sol generated from NumberTheory/EOSWidthMonotoneRamp.lean
import Mathlib
import Definitions.hex_c5.hex_12.Def_NumberTheory_EOSWidthMonotoneRamp
/-
# The exclusive-dimension reliability curve is a monotone ramp (no capacity cliff)

## Motivation (NET-27, `EOS-WIDTH-SHIFT-IS-A-MONOTONE-RAMP`)

An empirical study of a recurrent network with a boundary ("EOS") token whose learned
embedding occupies `k` *exclusive* parameter dimensions reported the reliability curve

| exclusive dims `k` | 0    | 1    | 2    | 4    | 8    |
|--------------------|------|------|------|------|------|
| `P(cure)`          | 0.25 | 0.33 | 0.83 | 1.00 | 1.00 |

with the qualitative reading: the curve is *monotone*, the benefit of extra dimensions is
*sublinear* (diminishing returns), and there is *no sharp critical width* — one exclusive
dimension is not sufficient, but no finite width makes success certain either.

## What is proved here

We give an exact finite-field model in which all four qualitative claims are theorems,
not observations.  Let `V` be a finite vector space over `𝔽_p` (`p` prime).  The boundary
token's exclusive subspace is modelled by a tuple `v : Fin k → V` of `k` independent
uniform draws, and the network's failure modes by a finite family `W : Fin m → Submodule 𝔽_p V`
of *proper* subspaces ("obstruction subspaces"): the run *fails* when the whole exclusive
subspace is swallowed by some obstruction, i.e. when `∃ j, ∀ i, v i ∈ W j`.

* `EOSWidthRamp.failCount_succ_le` — a fibration/prefix injection giving
  `failCount W (k+1) ≤ failCount W k * #V`, hence
* `EOSWidthRamp.failProb_antitone` / `EOSWidthRamp.cureProb_monotone` — **monotone ramp**;
* `EOSWidthRamp.failProb_pos` — failure probability is *strictly positive for every `k`*:
  **no finite width certifies a cure**, so there is no capacity cliff;
* `EOSWidthRamp.failProb_le` — union bound `P(fail) ≤ m · p^{-k}`: the curve does climb to 1;
* `EOSWidthRamp.cureProb_isMonotoneRamp` — the packaged law: `k ↦ P(cure)` is monotone,
  everywhere `< 1`, and tends to `1`;
* `EOSWidthRamp.hyperplane_cureProb` — in the single-hyperplane case the curve is *exactly*
  `1 - p^{-k}`, with `EOSWidthRamp.hyperplane_gain_strictAnti` (**sublinear benefit**:
  the marginal gain `(p-1)p^{-(k+1)}` strictly decreases) and
  `EOSWidthRamp.hyperplane_cureProb_one` (**the first exclusive dimension is not sufficient**);
* `EOSWidthRamp.cureProb_deficiency_two_sided` — the matching lower bound: the deficiency
  `1 - P(cure)` is pinned between `p^{-k}` and `m·p^{-k}`, so the ramp climbs at exactly the
  geometric rate;
* `EOSWidthRamp.width_sufficient` / `EOSWidthRamp.width_necessary` — a two-sided **design rule**:
  reliability `1 - ε` needs width `log_p(1/ε)` and is guaranteed by width `log_p(m/ε)`;
* `EOSWidthRamp.no_cliff` — the reliability curve is never a step function;
* `EOSWidthRamp.hyperplane_tsum_failProb` — the total failure mass `∑_k p^{-k} = p/(p-1)`,
  a number-theoretic invariant of the ramp;
* `EOSWidthRamp.concrete_isMonotoneRamp` and `EOSWidthRamp.ramp_two_values` — a concrete
  witness (`V = 𝔽_p`, obstruction `⊥`) showing the hypotheses are satisfiable, with the
  predicted `p = 2` values `0, 1/2, 3/4, 15/16, 255/256` at the experimental widths.

### Lab notes

The empirical failure masses `0.75, 0.67, 0.17, 0.00, 0.00` at `k = 0,1,2,4,8` are
compatible with the model's `min(1, m·p^{-k})` envelope for `p = 2`, `m ≈ 1` in the tail
(`p^{-2} = 0.25 ≥ 0.17`, `p^{-4} = 0.06`, `p^{-8} = 0.004`): the model predicts that the
observed "`0` failures at `k = 4, 8`" is a finite-sample effect, not an exact cliff — which
is precisely the theorem `failProb_pos`.
-/


open Module Filter Topology

open EOSWidthRamp

variable {p m : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V]

/-! ## Cardinalities over `𝔽_p` -/




/-! ## The model -/




/-! ## Exact counting -/

omit [Finite V] in
/-- The `k`-tuples inside a fixed subspace `W` number `(#W)^k`. -/
theorem card_tuples_mem (W : Submodule (ZMod p) V) (k : ℕ) :
    Nat.card {v : Fin k → V // ∀ i, v i ∈ W} = (Nat.card W) ^ k := by
  have e : {v : Fin k → V // ∀ i, v i ∈ W} ≃ (Fin k → W) :=
    { toFun := fun v i => ⟨v.1 i, v.2 i⟩
      invFun := fun v => ⟨fun i => (v i : V), fun i => (v i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp [Nat.card_congr e, Nat.card_fun]





/-! ## The reliability curve -/






/-! ## A matching lower bound: the ramp climbs at exactly the geometric rate `p^{-k}` -/




/-! ## The abstract notion of a monotone ramp -/





/-! ## The exact hyperplane curve: sublinear benefit and total failure mass -/


variable (W : Submodule (ZMod p) V)










/-! ## A two-sided design rule for the required width -/



/-! ## No sharp critical width, and a concrete instance of the law -/










open EOSWidthRamp in
theorem solution(hidx : Nat.card W * p = Nat.card V) (k : ℕ) :
    failProb (fun _ : Fin 1 => W) k = ((p : ℝ) ^ k)⁻¹ := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hcount : failCount (fun _ : Fin 1 => W) k = (Nat.card W) ^ k := by
    have e : {v : Fin k → V // ∃ _ : Fin 1, ∀ i, v i ∈ W} ≃
        {v : Fin k → V // ∀ i, v i ∈ W} :=
      { toFun := fun v => ⟨v.1, v.2.choose_spec⟩
        invFun := fun v => ⟨v.1, ⟨0, v.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [failCount, Nat.card_congr e, card_tuples_mem]
  have hNV : (Nat.card V : ℝ) = (Nat.card W : ℝ) * (p : ℝ) := by exact_mod_cast hidx.symm
  have hWpos : (0 : ℝ) < (Nat.card W : ℝ) := by
    have : 0 < Nat.card W := Nat.card_pos
    exact_mod_cast this
  have hppos : (0 : ℝ) < (p : ℝ) := by positivity
  rw [failProb, hcount, hNV, mul_pow]
  push_cast
  rw [div_eq_iff (by positivity), inv_mul_eq_div, eq_div_iff (by positivity)]
