-- Prove2me | Theorems.hex_e1.hex_d0.Thm_SelectionBiasReg_auction_reduction
-- name    : SelectionBiasReg.auction_reduction
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:58.363379+00:00
-- url     : https://prove2.me/theorems/e1d0449e-d435-5909-a7dd-6611e4e42e0d
-- title:
--   Section 5.5.2 — auctions with entry costs are an instance of Definition 4
-- statement:
--   In Definition 10, the latent value is $Y^\star=f^\star(X)+\xi$ with $\xi\perp X$, and the entry indicator $D$ may depend on $(X,Y^\star)$. The observation $(X,Y^\star$ if $D=1$ else $\emptyset)$ has the censored law $C_{f^\star,s^\star,D_X,Q^\star}$, where $s^\star(x,y)=\Pr(D=1\mid X=x,Y^\star=y)$.
--
--   Differences from the source:
--   - generalization: $X\subseteq\mathbb R^d$ → any measurable covariate space; reason: specializes to the paper's
--   - reading: $s^\star$ the conditional entry probability → the conclusion for every measurable $[0,1]$-valued version; reason: conditional probabilities are a.e.-defined
--   - encoding: ``direct instance of Definition 4'' → equality of laws with the censored law; reason: the meaning of the claim
--   - encoding: outcome space $\mathbb R\cup\{\emptyset\}$ → `Option ℝ` (`none` $=\emptyset$); reason: Lean convention; same instances
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Section 5.5.2 (unlabelled claim after Definition 10), p. 38

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Auctions with entry costs reduce to Definition 4** (Kher, Lee, Mehrotra and Zampetakis,
arXiv:2609.38608v1, Section 5.5.2, unlabelled claim after Definition 10, p. 38). In Definition 10
(covariates `X`, latent value `Y⋆ := f⋆(X) + ξ` with `ξ ⊥ X`, an entry indicator `D ∈ {0, 1}` that
may depend on `(X, Y⋆)`, observed `(X, Y⋆)` if `D = 1` and `(X, ∅)` if `D = 0`), the observation is
a direct instance of Definition 4: the latent value plays the role of the outcome and the entry
decision induces the selection function `s⋆(x, y) := Pr(D = 1 | X = x, Y⋆ = y)`.

**Formalization Note.** "Direct instance of Definition 4" is the equality of the law of the
observation with the censored law `C_{f⋆, s⋆, D_X, Q⋆}` (`D_X` the law of `X`, `Q⋆` the law of `ξ`),
for every measurable `[0, 1]`-valued version `s⋆` of the conditional entry probability. The entry
event is arbitrary (it may depend on `(X, Y⋆)` and on further randomness), as in Definition 10; the
feature space is any measurable space (the paper's `X ⊆ ℝ^d` is a special case, a generalization). -/
theorem auction_reduction {Xsp Ω : Type*} [MeasurableSpace Xsp] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Xsp) (ξ : Ω → ℝ) (Dsel : Set Ω)
    (f : Xsp → ℝ) (hX : Measurable X) (hξ : Measurable ξ) (hD : MeasurableSet Dsel)
    (hf : Measurable f) (hind : IndepFun X ξ P) (s : Xsp → ℝ → ℝ) (hs : IsSelector s)
    (hv : IsCondProbVersion P Dsel (fun ω => (X ω, f (X ω) + ξ ω)) (fun v => s v.1 v.2)) :
    P.map (censorOn Dsel X (fun ω => f (X ω) + ξ ω)) = censoredLaw f s (P.map X) (P.map ξ) := by sorry

end SelectionBiasReg
