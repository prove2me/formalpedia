-- Prove2me | Theorems.hex_ee.hex_76.Thm_ThermalShadow_corollary_1
-- name    : ThermalShadow.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:19.547713+00:00
-- url     : https://prove2.me/theorems/ee76d0f0-b034-5c97-a7ac-4a39a4624581
-- title:
--   Corollary 1 — one observable from $O(\log(1/\delta)/\varepsilon^2)$ copies with $O(1)$ Lindbladian time each; each copy stays $\rho$
-- statement:
--   For every jump-rate bound $\Lambda>0$ there is a constant $C>0$ such that for all $\varepsilon>0$ and $\delta\in(0,1)$ there are a time $0\le t\le C$, a number of copies $S\le C\log(2/\delta)/\varepsilon^2$, and, for every number $\ell$ of jump labels and coefficients $\lambda$, an estimator $g$ of the $S$ recorded label sequences, with the following property. Let $\rho$ be a full-rank state and $A$ Hermitian with $\|A\|\le1$. Let $(\{L_j\},C)$ be a $\rho$-detailed-balanced continuous-time measurement for $A$ with coefficients $\lambda$ and jump-rate bound $\Lambda$ (Definition 2). Then:
--   1. applying $E_t$ to each of $S$ independent copies of $\rho$, with labels distributed by the Duhamel–Dyson trajectory law, gives $|g-\operatorname{Tr}[\rho A]|\le\varepsilon$ with probability at least $1-\delta$;
--   2. $e^{s\mathcal L}[\rho]=\rho$ for every $s\ge0$: under exact simulation and marginalized labels each copy stays $\rho$.
--
--   Differences from the source:
--   - generalization: a Lindbladian as in Lemma 3, constants absolute → any ρ-detailed-balanced continuous-time measurement with jump-rate bound Λ; the constant C depends only on Λ; reason: Lemma 3's measurements have the absolute bound Λ₀, and C(Λ₀) gives the printed O(·)
--   - reading: S = O(log(1/δ)/ε²) → S ≤ C log(2/δ)/ε²; reason: a literal uniform bound C log(1/δ)/ε² tends to 0 as δ → 1 while one copy is needed for ε < 1; log(2/δ) is the standard reading and agrees up to constants for δ ≤ 1/2
--   - reading: we can estimate Tr[ρA] … using S samples and O(1) Lindbladian time per sample → t, S and the estimator g (which may use ℓ and the known coefficients λ) are fixed before ρ, A and the Lindbladian; the labels follow the Duhamel–Dyson law; reason: otherwise the estimate could be read off ρ and A; λ is 'known' in Definition 2
--   - generalization: each copy remains statistically the same (at the simulated time) → e^{s𝓛}[ρ] = ρ for every s ≥ 0; reason: the printed claim is the case s = t
--   - generalization: an n-qubit system (dimension 2^n) → any finite index type ι (nonempty where the statement needs it); reason: the proof never uses the tensor-product structure; ι = {0,1}^n is the printed case
-- source:
--   Chen, Gilyén, Efficiently estimating quantum thermal properties from exponentially fewer samples, arXiv:2603.16845v2, Corollary 1, p. 13

import Mathlib
import Definitions.hex_4f.hex_1e.Def_ThermalShadow_Lindblad

/-!
# Corollary 1 — estimating one observable through detailed-balanced continuous-time measurements

Chen, Gilyén, arXiv:2603.16845v2, Corollary 1, p. 13.

**Constants.** For every jump-rate bound `Λ > 0` there is a constant `C > 0`, depending only on
`Λ`.

**Procedure.** For `ε > 0` and `δ ∈ (0, 1)` there are
* a measurement time `0 ≤ t ≤ C` per copy (`O(1)` Lindbladian simulation time per sample),
* a number of copies `S ≤ C log(2/δ)/ε²` (`S = O(log(1/δ)/ε²)`), and
* for every number `ℓ` of jump labels and every coefficient vector `λ`, an estimator `g` of the
  `S` recorded label sequences.

All of these are fixed before the state and the Lindbladian.

**Guarantee.** Let `ρ` be a full-rank state and `A` Hermitian with `‖A‖ ≤ 1`. Let `({L_j}, C)` be a
`ρ`-detailed-balanced continuous-time measurement for `A` with coefficients `λ` and jump-rate
bound `Λ` (Definition 2). Then:
1. If `E_t` is applied to each of `S` independent copies of `ρ`, the jump labels of each copy
   follow the Duhamel–Dyson trajectory law (`labelProb`), and `|g − Tr[ρA]| ≤ ε` with probability
   at least `1 − δ`.
2. If the Lindbladian evolution is exact and all trajectory labels are marginalized, each copy
   stays `ρ`: `e^{s𝓛}[ρ] = ρ` for every `s ≥ 0`.
-/

namespace ThermalShadow

open Matrix

open Classical in
/-- **Corollary 1** (arXiv:2603.16845v2, p. 13). -/
theorem corollary_1 :
    ∀ Λ : ℝ, 0 < Λ → ∃ C : ℝ, 0 < C ∧
    ∀ ε δ : ℝ, 0 < ε → 0 < δ → δ < 1 →
    ∃ (t : ℝ) (S : ℕ), 0 ≤ t ∧ t ≤ C ∧ (S : ℝ) ≤ C * Real.log (2 / δ) / ε ^ 2 ∧
    ∀ (ℓ : ℕ) (lam : Fin ℓ → ℝ), ∃ g : (Fin S → List (Fin ℓ)) → ℝ,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ A Cc : Matrix ι ι ℂ) (L : Fin ℓ → Matrix ι ι ℂ),
      IsFullRank ρ → A.IsHermitian → opNorm A ≤ 1 → IsCTMeasurement ρ A Cc L lam Λ →
      (1 - δ ≤ ∑' o : Fin S → List (Fin ℓ),
          if |g o - expect ρ A| ≤ ε then ∏ s, labelProb t Cc L ρ (o s) else 0) ∧
      ∀ s : ℝ, 0 ≤ s → evolve s Cc L ρ = ρ := by sorry

end ThermalShadow
