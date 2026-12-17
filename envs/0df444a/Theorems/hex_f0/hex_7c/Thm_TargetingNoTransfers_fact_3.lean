-- Prove2me | Theorems.hex_f0.hex_7c.Thm_TargetingNoTransfers_fact_3
-- name    : TargetingNoTransfers.fact_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:50:32.177617+00:00
-- url     : https://prove2.me/theorems/f07cae00-2404-54d0-b349-a62cda6def30
-- title:
--   Fact 3 — CEEI, the representative-endowment Walrasian equilibrium and pure lottery equilibria implement exactly the pure option mechanism
-- statement:
--   Under the standing assumptions:
--   1. for the pure option mechanism $(q,x)$ there are prices $p$ making $(p,x)$ a CEEI, prices $p$ making $(p,x)$ a Walrasian equilibrium of the representative endowment economy, and a pure-strategy Nash equilibrium $a$ of the choice-based lottery whose induced allocation equals $x$ on $\Gamma$;
--   2. conversely, the allocation of every CEEI, of every Walrasian equilibrium of the representative endowment economy and of every pure-strategy Nash equilibrium of the choice-based lottery coincides $G$-a.e. with a pure option mechanism.
--
--   Differences from the source:
--   - generalization: primitives derived from a value distribution F (λ(Θ) = E[Σ_j V_j | Θ], G the law of Θ = V/Σ_j V_j) → abstract primitives P = (λ, g, s) with P.Standing: λ measurable, 0 ≤ λ ≤ C on Γ, λ > 0 G-a.e.; g a density of G on Γ satisfying Assumption 1; reason: the captain brief allows abstract primitives; every F-derived triple has these properties (λ bounded because V is, positive because F({0}) = 0), so the source statement is the special case
--   - reading: supplies s > 0 → every coordinate s_i > 0 (s ≫ 0); reason: Definition 1 needs q ∈ R^N_{++} with all supplies binding; Proposition 3 and Lemma 12 state s ≫ 0 and footnote 7 treats zero coordinates separately
--   - encoding: g ∈ H¹(Γ) (Assumption 1) with boundary and interface integrals taken with the Sobolev trace of g (p. 44) → the weak gradient (P.grad, weak-derivative identity against smooth test functions compactly supported in Γ°) and the trace (P.tr, Green's identity of Theorem 5 on Γ and on every pure-option region Γ_i(q)) are carried as data; reason: Mathlib has no Sobolev spaces or traces; for g ∈ H¹ these objects exist and are unique a.e. (the quasi-continuous representative is the trace on every such face), so no instance is excluded
--   - encoding: points and allocations in R^N, goods 1,…,N, m and σ the (N−1)- and (N−2)-dimensional Lebesgue/Hausdorff measures → EuclideanSpace ℝ (Fin N), goods Fin N, m and σ the normalized Hausdorff measures (ω_d/2^d)·μH[d]; reason: Hausdorff measure needs the Euclidean metric; the normalization makes μH[d] the d-dimensional surface measure
--   - encoding: allocation rules x : Γ → R^N_+ (measurability implicit in the integrals of (S'), (O')) → components of x are G-integrable (which carries a.e.-strong measurability); integrals of (S') are componentwise Bochner integrals; reason: a non-integrable rule cannot satisfy (S') in the paper's sense; this rules out the Bochner junk value 0
--   - reading: 'under the unit-demand interpretation' the pure option mechanism is a pure-strategy Nash equilibrium of the choice-based lottery → no extra condition: the lottery of Definition 3(iii) as defined (payoffs θ_j s_j/m_j in [0, ∞], s_j/0 = ∞); reason: the interpretation reads x_i(θ) as a probability and adds no formal constraint to Definition 3(iii)
--   - encoding: 'can be implemented ... as a pure-strategy Nash equilibrium of the choice-based lottery' → there is an equilibrium profile a whose induced allocation (s_{a(θ)}/m_{a(θ)}) e_{a(θ)} equals x(θ) for every θ ∈ Γ; reason: Lean convention for 'implements'
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Fact 3, p. 14

import Mathlib
import Definitions.hex_d4.hex_31.Def_TargetingNoTransfers_PureOption
import Definitions.hex_9c.hex_e7.Def_TargetingNoTransfers_Implementations

open MeasureTheory

namespace TargetingNoTransfers

/-- **Fact 3** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Fact 3, p. 14). The pure option mechanism can be implemented as a CEEI, as a
Walrasian equilibrium of the representative endowment economy, and, under the unit-demand
interpretation, as a pure-strategy Nash equilibrium of the choice-based lottery. Conversely,
each of these implementations induces the pure option mechanism, up to tie-breaking for a null
set of types.

**Formalization Note.**
* Implementation: for the pure option mechanism `(q, x)` there are prices making `(p, x)` a
  CEEI and a representative-endowment Walrasian equilibrium, and a pure-strategy Nash
  equilibrium of the choice-based lottery whose induced allocation is `x` on `Γ`.
* Converse: every CEEI, every such Walrasian equilibrium and every pure-strategy equilibrium of
  the lottery induces an allocation equal `G`-a.e. to a pure option mechanism.
* The "unit-demand interpretation" reads `x_i(θ)` as a probability of receiving good `i`; it
  adds no formal condition to Definition 3(iii).
-/
theorem fact_3 {N : ℕ} (P : Primitives N) (hP : P.Standing) :
    (∀ (q : Pt N) (x : Pt N → Pt N), IsPureOptionMech P.G P.s q x →
      (∃ p : Pt N, IsCEEI P.G P.s p x) ∧ (∃ p : Pt N, IsWalrasianRE P.G P.s p x) ∧
      ∃ a : Pt N → Fin N, IsLotteryNE P.G P.s a ∧ ∀ θ ∈ simplex N, lotteryAlloc P.G P.s a θ = x θ) ∧
    (∀ (p : Pt N) (x : Pt N → Pt N), IsCEEI P.G P.s p x →
      ∃ (q : Pt N) (x' : Pt N → Pt N), IsPureOptionMech P.G P.s q x' ∧ x =ᵐ[P.G] x') ∧
    (∀ (p : Pt N) (x : Pt N → Pt N), IsWalrasianRE P.G P.s p x →
      ∃ (q : Pt N) (x' : Pt N → Pt N), IsPureOptionMech P.G P.s q x' ∧ x =ᵐ[P.G] x') ∧
    (∀ a : Pt N → Fin N, IsLotteryNE P.G P.s a →
      ∃ (q : Pt N) (x' : Pt N → Pt N), IsPureOptionMech P.G P.s q x' ∧
        lotteryAlloc P.G P.s a =ᵐ[P.G] x') := by sorry

end TargetingNoTransfers
