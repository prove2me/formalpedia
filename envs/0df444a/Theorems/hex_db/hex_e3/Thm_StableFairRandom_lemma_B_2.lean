-- Prove2me | Theorems.hex_db.hex_e3.Thm_StableFairRandom_lemma_B_2
-- name    : StableFairRandom.lemma_B_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:48:40.354056+00:00
-- url     : https://prove2.me/theorems/dbe3390e-1ae9-5d0d-956b-60f7008a500e
-- title:
--   Lemma B.2 — order-preserving coupling of optimal decompositions of z ≤ x
-- statement:
--   Let $Q=\{0,1,\dots,q\}^E$ and let $f,g:\mathbb Z^E\to\mathbb R\cup\{-\infty\}$ be normalized ($f(0)=g(0)=0$) M♮-concave functions with $\mathrm{dom}(f),\mathrm{dom}(g)\subseteq Q$. For every $0\le z\le x\le q\mathbf 1$ with $z\in\mathrm{conv}(\mathrm{dom} f)$ and $x\in\mathrm{conv}(\mathrm{dom} g)$, there is a lottery $\lambda$ on pairs $(p,s)\in Q\times Q$ such that $p\in\mathrm{dom}(f)$, $s\in\mathrm{dom}(g)$ and $p\le s$ whenever $\lambda_{(p,s)}>0$, $\sum\lambda_{(p,s)}p=z$, $\sum\lambda_{(p,s)}s=x$, $\sum\lambda_{(p,s)}f(p)=\bar f(z)$ and $\sum\lambda_{(p,s)}g(s)=\bar g(x)$.
--
--   Differences from the source:
--   - encoding: lottery $\lambda$ on $Q\times Q$ → finitely supported `((E → ℤ) × (E → ℤ)) →₀ ℝ`, nonnegative with total weight 1, every support pair in $\mathrm{dom} f\times\mathrm{dom} g$; reason: support in $\mathrm{dom} f\times\mathrm{dom} g\subseteq Q\times Q$, so the lotteries are the same
--   - encoding: concave closure $\bar v(z)=\max\{E_\mu[v(X)] : \mu\in\Delta(\mathrm{dom}\,v), E_\mu[X]=z\}$, $-\infty$ if no lottery (eq. (1)) → `ConstrainedTrading.concaveExt v z`, an `EReal` supremum over finite convex representations of $z$ by integer points; reason: dom $v$ is finite, so the supremum is attained and equals the maximum; both are $-\infty$ off conv dom $v$
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Lemma B.2, p. 30

import Mathlib
import Definitions.hex_28.hex_18.Def_ConstrainedTrading_MNatConcave
import Definitions.hex_71.hex_64.Def_ConstrainedTrading_concaveExt
import Definitions.hex_01.hex_95.Def_StableFairRandom_Choice
import Definitions.hex_2e.hex_b5.Def_StableFairRandom_Lottery

namespace StableFairRandom

open ConstrainedTrading

/-- **Lemma B.2** (Imamura and Kawase, arXiv:2606.18574v2, Lemma B.2, p. 30). Let
`Q = {0,1,…,q}^E` and let `f, g : ℤ^E → ℝ ∪ {−∞}` be normalized M♮-concave functions with
`dom(f), dom(g) ⊆ Q`. For every `0 ≤ z ≤ x ≤ q1` with `z ∈ conv(dom f)` and
`x ∈ conv(dom g)` there is a lottery `λ` on pairs `(p, s) ∈ Q × Q` such that `p ∈ dom(f)`,
`s ∈ dom(g)` and `p ≤ s` whenever `λ_{(p,s)} > 0`, `Σ λ_{(p,s)} p = z`, `Σ λ_{(p,s)} s = x`,
`Σ λ_{(p,s)} f(p) = f̄(z)` and `Σ λ_{(p,s)} g(s) = ḡ(x)`.

**Formalization Note.** "Normalized" is `f(0) = 0` (Appendix B, p. 29). `λ` is a finitely
supported probability distribution on `ℤ^E × ℤ^E`; its support lies in `Q × Q` because it
lies in `dom f × dom g`. Expected values are in `EReal`; `f̄ = concaveExt f`. -/
theorem lemma_B_2 {E : Type*} [Fintype E] [DecidableEq E] (q : ℕ) (hq : 0 < q)
    (f g : (E → ℤ) → WithBot ℝ) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf : MNatConcave f) (hg : MNatConcave g) (hfQ : DomInBox q f) (hgQ : DomInBox q g)
    (z x : E → ℝ) (hz0 : 0 ≤ z) (hzx : z ≤ x) (hxq : x ≤ fun _ => (q : ℝ))
    (hzf : z ∈ convDom f) (hxg : x ∈ convDom g) :
    ∃ lam : ((E → ℤ) × (E → ℤ)) →₀ ℝ, IsDistribution lam ∧
      (∀ ps ∈ lam.support, f ps.1 ≠ ⊥ ∧ g ps.2 ≠ ⊥ ∧ ps.1 ≤ ps.2) ∧
      (∀ e, (lam.sum fun ps w => w * (ps.1 e : ℝ)) = z e) ∧
      (∀ e, (lam.sum fun ps w => w * (ps.2 e : ℝ)) = x e) ∧
      lotteryValue (fun ps : (E → ℤ) × (E → ℤ) => f ps.1) lam = concaveExt f z ∧
      lotteryValue (fun ps : (E → ℤ) × (E → ℤ) => g ps.2) lam = concaveExt g x := by sorry

end StableFairRandom
