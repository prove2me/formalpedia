-- Prove2me | Theorems.hex_ee.hex_46.Thm_StableFairRandom_lemma_B_1
-- name    : StableFairRandom.lemma_B_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:53:11.801654+00:00
-- url     : https://prove2.me/theorems/ee46e31b-9bb9-5b7b-bfa7-19c8d5c5c74e
-- title:
--   Lemma B.1 — two M♮-concave functions have a common optimal decomposition
-- statement:
--   Let $Q=\{0,1,\dots,q\}^E$ and let $f,g:\mathbb Z^E\to\mathbb R\cup\{-\infty\}$ be M♮-concave functions with nonempty effective domains contained in $Q$. For every $z\in\mathrm{conv}(\mathrm{dom} f)\cap\mathrm{conv}(\mathrm{dom} g)$, we have $\Lambda_f(z)\cap\Lambda_g(z)\ne\varnothing$.
--
--   Differences from the source:
--   - encoding: $\lambda\in\Delta(Q)$ → finitely supported `(E → ℤ) →₀ ℝ`, nonnegative, total weight 1, support in $Q$; reason: Lean convention; same distributions
--   - encoding: concave closure $\bar v(z)=\max\{E_\mu[v(X)] : \mu\in\Delta(\mathrm{dom}\,v), E_\mu[X]=z\}$, $-\infty$ if no lottery (eq. (1)) → `ConstrainedTrading.concaveExt v z`, an `EReal` supremum over finite convex representations of $z$ by integer points; reason: dom $v$ is finite, so the supremum is attained and equals the maximum; both are $-\infty$ off conv dom $v$
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Lemma B.1, p. 30

import Mathlib
import Definitions.hex_28.hex_18.Def_ConstrainedTrading_MNatConcave
import Definitions.hex_01.hex_95.Def_StableFairRandom_Choice
import Definitions.hex_2e.hex_b5.Def_StableFairRandom_Lottery

namespace StableFairRandom

open ConstrainedTrading

/-- **Lemma B.1** (Imamura and Kawase, arXiv:2606.18574v2, Lemma B.1, p. 30). Let
`Q = {0,1,…,q}^E` and let `f, g : ℤ^E → ℝ ∪ {−∞}` be M♮-concave functions with nonempty
effective domains contained in `Q`. For every `z ∈ conv(dom f) ∩ conv(dom g)`,
`Λ_f(z) ∩ Λ_g(z) ≠ ∅`.

**Formalization Note.** `Λ_f(z)` is `optimalDecomps q f z` (lotteries in `Δ(Q)` supported on
`dom f` with mean `z` and expected value `f̄(z)`); `conv(dom f)` is `convDom f`. -/
theorem lemma_B_1 {E : Type*} [Fintype E] [DecidableEq E] (q : ℕ) (hq : 0 < q)
    (f g : (E → ℤ) → WithBot ℝ) (hf : MNatConcave f) (hg : MNatConcave g)
    (hfne : ∃ t, f t ≠ ⊥) (hgne : ∃ t, g t ≠ ⊥) (hfQ : DomInBox q f) (hgQ : DomInBox q g)
    (z : E → ℝ) (hz : z ∈ convDom f ∩ convDom g) :
    (optimalDecomps q f z ∩ optimalDecomps q g z).Nonempty := by sorry

end StableFairRandom
