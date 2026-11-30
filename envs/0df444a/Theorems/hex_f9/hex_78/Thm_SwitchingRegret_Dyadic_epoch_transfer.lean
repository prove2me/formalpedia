-- Prove2me | Theorems.hex_f9.hex_78.Thm_SwitchingRegret_Dyadic_epoch_transfer
-- name    : SwitchingRegret.Dyadic.epoch_transfer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:05:15.702297+00:00
-- url     : https://prove2.me/theorems/f978fbdc-f1ec-5ddb-9846-6bdc1094edf1
-- title:
--   Transfer of per-epoch continuation expectations to the run
-- statement:
--   Let $2\le K<T$, $\ell\in[0,1]^{T\times K}$, $j\in\{1,\ldots,T\}$, and let $G(\tau,\xi)$ be a real function of a start round $\tau$ and an epoch seed $\xi$, measurable in $\xi$ for each $\tau\in\{1,\ldots,T\}$ and uniformly bounded. Let $\tau_j(\omega)$ be the first round of epoch $j$ in the run with seed $\omega$ and $\omega_j$ the epoch-$j$ seed. Then $F(\omega)=\mathbb 1\{\tau_j\le T\}\,G(\tau_j(\omega),\omega_j)$ is integrable and
--   $$\mathbb E[F]=\mathbb E\Bigl[\mathbb 1\{\tau_j\le T\}\int G(\tau_j,\xi)\,\mathrm{Law}(d\xi)\Bigr],$$
--   where $\mathrm{Law}$ is the law of one epoch seed. In words: conditional on the history before epoch $j$, the epoch seed is fresh, so a per-epoch bound proved for every deterministic start round transfers to the random start round.
-- source:
--   Mengxiao Zhang, Toward Optimal Switching Regret for Multi-Armed Bandits with Oblivious Adversary, STOC 2027 submission #99, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/99.pdf, Appendix A.1 (conditioning on $\mathcal F_j$; the epoch-$j$ seeds are fresh given $\mathcal F_j$) and Lemma 4.8 proof eq. (22)

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic

theorem epoch_transfer {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (j : ℕ) (hj : j ∈ Finset.Icc 1 T)
    (G : ℕ → EpochSeed T → ℝ) (hGm : ∀ tau ∈ Finset.Icc 1 T, Measurable (G tau))
    (hGb : ∃ M : ℝ, ∀ tau ∈ Finset.Icc 1 T, ∀ xi, |G tau xi| ≤ M) :
    let F := fun omega : RunSeed T => if epochStart (run ell omega) j ≤ T then
      G (epochStart (run ell omega) j) (omega (timeKey T j)) else 0
    Integrable F (runLaw T) ∧
      ∫ omega, F omega ∂runLaw T = ∫ omega, (if epochStart (run ell omega) j ≤ T then
        ∫ xi, G (epochStart (run ell omega) j) xi ∂epochLaw T else 0) ∂runLaw T := by sorry

end SwitchingRegret.Dyadic
