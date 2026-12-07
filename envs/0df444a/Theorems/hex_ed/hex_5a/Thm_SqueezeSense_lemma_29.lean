-- Prove2me | Theorems.hex_ed.hex_5a.Thm_SqueezeSense_lemma_29
-- name    : SqueezeSense.lemma_29
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:54.264502+00:00
-- url     : https://prove2.me/theorems/ed5ab51c-7bda-53f1-8c2e-ff799de275c9
-- title:
--   Lemma 29 — a uniform $T$-time-tree bound forces $n\ge 1/(3C)$ blocks
-- statement:
--   Consider the simplified access model with $T\in\mathbb N_+$, $z\ge1$ and block laws $\{q_s\}$. Assume $C>0$ satisfies $\mathbb E_{s\neq0}\tfrac12\|P^{(\mathcal T)}_s-P^{(\mathcal T)}_0\|_1\le C$ for every $T$-time tree $\mathcal T$ (H72). If Problem 26 can be solved with success probability at least $2/3$ using total sensing time $nT$, then
--   $$n\ge\frac{1}{3C}\qquad\text{(H73)}.$$
--
--   Differences from the source:
--   - encoding: leaf probabilities P(l) of trees whose outcomes are continuous ('sums read as integrals') → leaf densities on the transcript space, i.e. the disjoint union over lengths of products of Lebesgue measures on ℝ² (coin outcomes: density 1 on [0,1]²); a T-time tree's unit node outcome is the attached unit-time tree's transcript; reason: this is the paper's own reading ('when the leaf space has continuous components, the sum is understood as the corresponding integral')
--   - generalization: trees whose nodes prescribe experiments only → trees that may also contain coin nodes (a signal-independent uniform sample of [0,1]²); reason: covers the internal randomness needed by Lemma 24's simulation; the coin-free trees are the paper's trees, so the statement specializes to the source
--   - encoding: total variation distances, L¹ norms and expectations as real numbers → values in ℝ≥0∞ (Lebesgue integrals of non-negative functions), compared with ENNReal.ofReal of the paper's bound; reason: avoids junk values of real integrals; the paper's quantities are finite and equal
-- source:
--   arXiv:2609.38678v1, Lemma 29, p. 68

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 29: in the simplified access model (`T ≥ 1`, `z ≥ 1`, block laws `q_s`), if `C > 0`
bounds `E_{s≠0} ½‖P_s^{(𝒯)} - P_0^{(𝒯)}‖₁` for every `T`-time tree (H72), and a full-time tree of
total sensing time `nT` solves Problem 26 with success probability at least `2/3`, then
`n ≥ 1/(3C)` (H73). -/
theorem lemma_29 (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z)
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ)) (C : ℝ) (hC0 : 0 < C)
    (hC : ∀ B : TTree, B.IsTTimeTree T →
      avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) *
        tInt (fun l => ediff (B.leafLaw (vz z) (q s) l) (B.leafLaw (vz z) (q (zeroStr T)) l))) ≤ ENNReal.ofReal C)
    (n : ℕ) (F : FTree T ((Fin T → Bool) → Bool)) (hF : F.Valid ((n * T : ℕ) : ℝ) n 0)
    (hsucc : (2 / 3 : ENNReal) ≤ succ26 (vz z) F q) :
    1 / (3 * C) ≤ n := by sorry

end SqueezeSense
