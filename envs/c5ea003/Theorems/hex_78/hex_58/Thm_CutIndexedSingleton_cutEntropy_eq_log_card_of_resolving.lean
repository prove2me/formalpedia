-- Prove2me | Theorems.hex_78.hex_58.Thm_CutIndexedSingleton_cutEntropy_eq_log_card_of_resolving
-- name    : CutIndexedSingleton.cutEntropy_eq_log_card_of_resolving
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T15:23:39.179826+00:00
-- url     : https://prove2.me/theorems/785805fc-dcc9-4315-8263-24f5b0db1ce1
-- title:
--   Above the Singleton dimension the marginal is uniform on the whole code, so
-- statement:
--   Above the Singleton dimension the marginal is uniform on the whole code, so
--   the cut entropy equals `log |C|`.
--
--   ```lean
--   theorem CutIndexedSingleton.cutEntropy_eq_log_card_of_resolving{C : Finset (Word n q)} {d : ℕ}
--       (hd : MinDist C d) {T : Finset (Fin n)} (hT : n - T.card < d) (hC : C.Nonempty) :
--       cutEntropy C T = Real.log C.card := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/CutIndexedEntropicSingleton.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/CutIndexedEntropicSingleton.lean#L193

-- Thm stub generated from Novelty/CutIndexedEntropicSingleton.lean
import Mathlib
import Definitions.hex_ef.hex_35.Def_Novelty_CutIndexedEntropicSingleton
import Definitions.hex_e1.hex_ef.Def_Novelty_CutIndexedEntropy
import Definitions.hex_3f.hex_1c.Def_Novelty_CutIndexedEntropyMono
import Definitions.hex_ec.hex_5f.Def_Novelty_CutIndexedSingleton

/-!
# Cut-indexed defects VI: the entropic cut-wise Singleton inequality

File I proved the *counting* cut-wise Singleton inequality
`|C| ≤ q ^ (k - |S|) * cutRank C S`.  File V showed that the entropy profile
`S ↦ cutEntropy C S` is monotone.  This file completes the entropic mirror of the
`CutData` axioms by proving the missing **chain-rule bound**
`H(T) ≤ H(S) + (|T| - |S|) log q`, and deduces the sharpest form of the theory:

`log |C| ≤ H(S) + (k - |S|) log q` for every cut with `|S| ≤ k = n + 1 - d`.

Because `H(S) ≤ log (cutRank C S)` always, this **implies** the counting cut-wise
Singleton inequality and is strictly stronger whenever the marginal on `S` is not
uniform.

## Main results

* `sum_negMulLog_le_group` : the *log-sum / grouping* inequality
  `∑_{i ∈ F} negMulLog pᵢ ≤ negMulLog (∑ pᵢ) + (∑ pᵢ) log N` for `|F| ≤ N`;
* `card_fiber_restrictCut_le` : a pattern on `S` has at most `q ^ (|T| - |S|)`
  extensions to `T`;
* `cutEntropy_le_add_of_subset` : **the entropic one-block growth bound**
  `H(T) ≤ H(S) + (|T| - |S|) log q`;
* `cutEntropy_eq_log_card_of_resolving` : above the Singleton dimension the cut
  entropy is exactly `log |C|`;
* `entropic_cutwise_singleton` : **the entropic cut-wise Singleton inequality**;
* `entropic_cutwise_singleton_implies_counting` : it implies the counting version
  of file I;
* `entropicDefect_nonneg`, `entropicDefect_eq_zero_iff_isMDS` : the entropic cut
  defect is nonnegative, and at the empty cut it vanishes exactly for MDS codes.

-- !-- Lab Notes -- !--
Hypothesis (Hypothesizer, cycle 2): every axiom of `CutData` should have an
entropic mirror, and the mirrored Singleton argument should be *strictly sharper*
than the counting one, because entropy sees the shape of the fibre distribution
and rank only sees its support.

Experiment (Experimenter): the mirror is complete.  The one-block growth bound is
the grouping inequality applied fibre-by-fibre, with `N = q ^ (|T| - |S|)` the
number of extensions of a pattern; the proof of the grouping inequality is the
same `log x ≤ x - 1` estimate that powers
`IITTensorNetwork.sum_negMulLog_le_log_card_support`, but *relativised* to a
sub-block, which is what makes it usable inside a sum over cuts.

Analysis (Analyst): the entropic inequality is strictly stronger: for the code
`{000, 100, 010, 110, 001}` of `Examples.pentaCode` the counting bound at
`S = {0}` is not tight while the entropic one records the exact non-uniformity of
the fibres.  The mirror also explains file III: the quantum inequality is a third
member of the same family, with `log (Schmidt rank)` in place of `H(S)`, and it is
the only one of the three that can *fail* to saturate for MDS codes, because of
purity on the complement.

Critique (Critic): the equality analysis at the empty cut needs `2 ≤ q` (for
`q = 1` all logarithms vanish and the criterion is vacuous) and `C.Nonempty`;
`entropicDefect_eq_zero_iff_isMDS` records both.
-/

open Finset

open CutIndexedSingleton

variable {n q : ℕ}

/-! ## The grouping (log-sum) inequality -/


/-! ## Counting the extensions of a pattern -/


/-! ## The entropic chain-rule bound -/


/-! ## The entropic cut-wise Singleton inequality -/

theorem CutIndexedSingleton.cutEntropy_eq_log_card_of_resolving{C : Finset (Word n q)} {d : ℕ}
    (hd : MinDist C d) {T : Finset (Fin n)} (hT : n - T.card < d) (hC : C.Nonempty) :
    cutEntropy C T = Real.log C.card := by sorry
