-- Prove2me | Theorems.hex_f3.hex_8b.Thm_AmortChanDiv_proposition_7
-- name    : AmortChanDiv.proposition_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:25.506185+00:00
-- url     : https://prove2.me/theorems/f38befcf-4233-50da-8998-c4efd4752b1c
-- title:
--   Proposition 7 — joint convexity of $\mathbf D^{\mathcal A}$
-- statement:
--   If the generalized divergence has the direct-sum property (49), then for a probability distribution $p$ on a finite set $X$ and quantum channels $N^x,M^x$: $\mathbf D^{\mathcal A}(\sum_xp(x)N^x\|\sum_xp(x)M^x)\le\sum_xp(x)\mathbf D^{\mathcal A}(N^x\|M^x)$ (69).
--
--   Differences from the source:
--   - encoding: Σ_x p(x) D^A(N^x‖M^x) with real weights → Σ_x (p x : EReal) * amortD …, channels mixed as Σ_x (p x : ℂ) • N x; reason: EReal arithmetic (0 · ⊤ = 0); same mixture
--   - encoding: generalized divergence D : S(A)×S(A) → ℝ∪{+∞} obeying data processing (45) for arbitrary systems and channels → D : DivFamily (a function on every finite system) with IsGenDiv D: never −∞ on states and data processing under every CPTP map between finite systems; reason: same objects; values off states are never used
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: D(N(ρ)‖M(σ)) − D(ρ‖σ) in (52)/(118), undefined when both terms are +∞ → EReal subtraction (⊤ − ⊤ = ⊥): a pair with D(ρ‖σ) = +∞ never raises the supremum; reason: only excludes the undefined ∞ − ∞ terms
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Proposition 7, p. 16

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Proposition 7** (Joint convexity, p. 16). If the generalized divergence has the direct-sum
property (49), then `D^A(Σ_x p(x) N^x ‖ Σ_x p(x) M^x) ≤ Σ_x p(x) D^A(N^x‖M^x)` (69). -/
theorem proposition_7 [Nonempty a] {x : Type} [Fintype x] [DecidableEq x] (D : DivFamily)
    (hD : IsGenDiv D) (hDS : HasDirectSum D) (p : x → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (N M : x → MatrixMap a b ℂ) (hN : ∀ i, IsCPTP (N i))
    (hM : ∀ i, IsCPTP (M i)) :
    amortD D (∑ i, (p i : ℂ) • N i) (∑ i, (p i : ℂ) • M i) ≤
      ∑ i, ((p i : ℝ) : EReal) * amortD D (N i) (M i) := by sorry

end AmortChanDiv
