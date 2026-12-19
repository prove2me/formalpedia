-- Prove2me | Theorems.hex_dd.hex_1b.Thm_MultidimBFM_lemma_4_6
-- name    : MultidimBFM.lemma_4_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:11:03.644461+00:00
-- url     : https://prove2.me/theorems/dd1bad89-65fe-5555-ac9a-8090c8fce9a4
-- title:
--   Lemma 4.6 — pruning lemma for superadditive costs (corrected: Val > 0 or max_{e∈S} g(e) > 0)
-- statement:
--   Let $g:2^U\to\mathbb R_+$ be subadditive (normalized), $c:2^U\to\mathbb R_+$ superadditive, $\mathrm{Val}\ge0$ and $S\subseteq U$ with $\mathrm{Val}>0$ or $\max_{e\in S}g(e)>0$, with $c(S)\le B$. Then there is $T\subseteq S$ with $c(T)\le B/2$ and
--   $$\min\{g(S)-\mathrm{Val},\ \mathrm{Val}\}-\max_{e\in S}g(e)<g(T)\le\mathrm{Val}.$$
--
--   Differences from the source:
--   - reading: g : 2^U → ℝ₊ subadditive → additionally g(∅) = 0; reason: the standing normalization of p. 10 ("we will always assume that v is normalized"); g plays the role of a valuation
--   - correction: Val ∈ ℝ₊ (Lemma 4.6) → 0 ≤ Val and (0 < Val or 0 < max_{e ∈ S} g(e)); reason: at Val = 0 the claim fails exactly when g(e) = 0 for every e ∈ S (then g vanishes on all subsets of S by subadditivity and the strict inequality reads 0 < 0; e.g. g ≡ 0, DISPROOF.md §3); when Val = 0 and some e ∈ S has g(e) > 0, T = ∅ satisfies the claim, so only the failing case is excluded
--   - encoding: c superadditive → c(S) + c(T) ≤ c(S ∪ T) for disjoint S, T (IsSuperadditive); reason: superadditivity of set functions is over disjoint sets (for all S, T it would force c ≡ 0); p. 35 prints the subadditive inequality by mistake
--   - encoding: max_{e ∈ S} g(e) → fmax S (g {·}), which is 0 for S = ∅; reason: for S = ∅ the set T = ∅ satisfies the claim under the paper’s convention max ∅ = −∞ and under this one
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Lemma 4.6, p. 17, PDF 18

import Mathlib
import Definitions.hex_ba.hex_39.Def_MultidimBFM_Setting

namespace MultidimBFM

/-- **Lemma 4.6** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design,
arXiv:2508.09367v3, Lemma 4.6, p. 17, PDF 18; corrected: `Val > 0` or `max_{e ∈ S} g(e) > 0`).
Let `g : 2^U → ℝ₊` be subadditive and `c : 2^U → ℝ₊` superadditive, `Val ∈ ℝ₊`, and `S ⊆ U` with
`c(S) ≤ B`, excluding the case `Val = 0 = max_{e ∈ S} g(e)`. Then there is `T ⊆ S` with
`c(T) ≤ B/2` and `min{g(S) − Val, Val} − max_{e ∈ S} g(e) < g(T) ≤ Val`.

**Formalization Note.** The printed `Val ∈ ℝ₊` admits `Val = 0`. There the claim fails exactly
when every `e ∈ S` has `g(e) = 0` (`g ≡ 0`: `0 < 0`), and holds otherwise (`T = ∅`). So only
that case is excluded: `0 ≤ Val` and `0 < Val ∨ 0 < max_{e ∈ S} g(e)` (DISPROOF.md).
Superadditivity is over disjoint sets; with `c ≥ 0` it makes `c` monotone and normalized.
`max_{e ∈ S} g(e)` is `fmax S (g {·})` (`0` for `S = ∅`, where `T = ∅` works for `Val > 0`).
`g(∅) = 0` is the standing normalization. -/
theorem lemma_4_6 {n : ℕ} (c : Finset (Fin n) → ℝ) (hcnn : ∀ S, 0 ≤ c S)
    (hcsup : IsSuperadditive c) (B : ℝ) (g : Finset (Fin n) → ℝ)
    (hg0 : g ∅ = 0) (hgnn : ∀ S, 0 ≤ g S) (hsub : IsSubadditive g)
    (Val : ℝ) (hVal0 : 0 ≤ Val) (S : Finset (Fin n))
    (hVal : 0 < Val ∨ 0 < fmax S (fun e => g {e})) (hS : c S ≤ B) :
    ∃ T ⊆ S, c T ≤ B / 2 ∧
      min (g S - Val) Val - fmax S (fun e => g {e}) < g T ∧ g T ≤ Val := by sorry

end MultidimBFM
