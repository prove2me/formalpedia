-- Prove2me | Theorems.hex_ee.hex_73.Thm_MayersUSQC_lemma_2
-- name    : MayersUSQC.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:44.088841+00:00
-- url     : https://prove2.me/theorems/ee734f37-7419-5aef-b48d-dd64a4ff7b3b
-- title:
--   Lemma 2 (fictive test lemma) — $\mathcal P_T\Rightarrow_{\mu(\beta,n_D)}\mathcal P_E$
-- statement:
--   Let $D$ be a finite set of positions ($n_D=|D|$) and $e$ a string of errors on $D$. Each position is independently put in $T$ with probability $p_T$, in $E$ with probability $p_E$, or discarded with probability $1-p_T-p_E$ ($p_T,p_E\ge0$, $p_T+p_E\le1$). Let $d_X$ be the number of errors in $X$, $\mathcal P_T$ the event $d_T<\delta p_Tn_D$ and $\mathcal P_E$ the event $d_E<(\delta+\beta)p_En_D$, for a real parameter $\delta$ and $\beta>0$. Then
--   $$\Pr(\mathcal P_T\wedge\neg\mathcal P_E)\le\mu(\beta,n_D)=\exp\Big(\frac{-\beta^2\min\{p_T^2,p_E^2\}}{2\delta+\beta}n_D+\frac{2\beta^2p_E^2}{(2\delta+\beta)^2}\Big).$$
--
--   Differences from the source:
--   - encoding: random subsets T, E of D → a random labelling ℓ : D → {T, E, discarded} with independent positions, Pr summed over labellings; reason: the same random experiment
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Lemma 2, p. 358

import Mathlib
import Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling

namespace MayersUSQC

open Classical in
/-- arXiv:quant-ph/9802025 (J. ACM 48(3) text), Lemma 2 (the fictive test lemma, p. 358): consider
a set of positions `D` and a string of errors `e` on `D`; every position of `D` is independently put
in `T` with probability `p_T`, in `E` with probability `p_E`, or discarded with probability
`1 − p_T − p_E`. With `n_D = |D|` and `d_X` the number of errors in `X`, let `𝒫_T` be the event
`d_T < δ p_T n_D` and `𝒫_E` the event `d_E < (δ + β) p_E n_D`, for a parameter `δ` and any `β > 0`.
Then `𝒫_T ⇒_{μ(β, n_D)} 𝒫_E`, i.e. `Pr(𝒫_T ∧ ¬𝒫_E) ≤ μ(β, n_D)` with
`μ(β, n_D) = exp(−β² min{p_T², p_E²} n_D / (2δ + β) + 2β² p_E² / (2δ + β)²)`. -/
theorem lemma_2 {D : Type*} [Fintype D] [DecidableEq D] (e : D → ZMod 2) (pT pE δ β : ℝ)
    (hpT : 0 ≤ pT) (hpE : 0 ≤ pE) (hsum : pT + pE ≤ 1) (hβ : 0 < β) :
    ∑ ℓ : D → Label,
        (if (labelErrors e ℓ .inT : ℝ) < δ * pT * Fintype.card D ∧
            ¬ ((labelErrors e ℓ .inE : ℝ) < (δ + β) * pE * Fintype.card D)
          then labellingProb pT pE ℓ else 0) ≤
      fictiveMu δ pT pE β (Fintype.card D) := by sorry

end MayersUSQC
