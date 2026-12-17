-- Prove2me | Theorems.hex_fa.hex_51.Thm_TargetingNoTransfers_fact_1
-- name    : TargetingNoTransfers.fact_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:50:39.140661+00:00
-- url     : https://prove2.me/theorems/fa513d42-5490-5125-9dfd-65a0891d287b
-- title:
--   Fact 1 — the pure option mechanism exists and is unique up to null ties
-- statement:
--   Under the standing assumptions a pure option mechanism $(q,x)$ exists, and for any two pure option mechanisms $(q,x)$ and $(q',x')$, $q=q'$ and $x=x'$ $G$-almost everywhere.
--
--   Differences from the source:
--   - generalization: primitives derived from a value distribution F (λ(Θ) = E[Σ_j V_j | Θ], G the law of Θ = V/Σ_j V_j) → abstract primitives P = (λ, g, s) with P.Standing: λ measurable, 0 ≤ λ ≤ C on Γ, λ > 0 G-a.e.; g a density of G on Γ satisfying Assumption 1; reason: the captain brief allows abstract primitives; every F-derived triple has these properties (λ bounded because V is, positive because F({0}) = 0), so the source statement is the special case
--   - reading: supplies s > 0 → every coordinate s_i > 0 (s ≫ 0); reason: Definition 1 needs q ∈ R^N_{++} with all supplies binding; Proposition 3 and Lemma 12 state s ≫ 0 and footnote 7 treats zero coordinates separately
--   - encoding: g ∈ H¹(Γ) (Assumption 1) with boundary and interface integrals taken with the Sobolev trace of g (p. 44) → the weak gradient (P.grad, weak-derivative identity against smooth test functions compactly supported in Γ°) and the trace (P.tr, Green's identity of Theorem 5 on Γ and on every pure-option region Γ_i(q)) are carried as data; reason: Mathlib has no Sobolev spaces or traces; for g ∈ H¹ these objects exist and are unique a.e. (the quasi-continuous representative is the trace on every such face), so no instance is excluded
--   - encoding: points and allocations in R^N, goods 1,…,N, m and σ the (N−1)- and (N−2)-dimensional Lebesgue/Hausdorff measures → EuclideanSpace ℝ (Fin N), goods Fin N, m and σ the normalized Hausdorff measures (ω_d/2^d)·μH[d]; reason: Hausdorff measure needs the Euclidean metric; the normalization makes μH[d] the d-dimensional surface measure
--   - encoding: allocation rules x : Γ → R^N_+ (measurability implicit in the integrals of (S'), (O')) → components of x are G-integrable (which carries a.e.-strong measurability); integrals of (S') are componentwise Bochner integrals; reason: a non-integrable rule cannot satisfy (S') in the paper's sense; this rules out the Bochner junk value 0
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Fact 1, p. 12

import Mathlib
import Definitions.hex_d4.hex_31.Def_TargetingNoTransfers_PureOption

open MeasureTheory

namespace TargetingNoTransfers

/-- **Fact 1** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Fact 1, p. 12). The pure option mechanism exists and is unique up to
tie-breaking for a null set of types.

**Formalization Note.** Under the standing assumptions: some pure option mechanism `(q, x)`
exists (Definition 1: `q ≫ 0`, every type gets a favourite pure option, all supplies bind), and
any two `(q, x)`, `(q', x')` have `q = q'` and `x = x'` `G`-a.e.
-/
theorem fact_1 {N : ℕ} (P : Primitives N) (hP : P.Standing) :
    (∃ q : Pt N, ∃ x : Pt N → Pt N, IsPureOptionMech P.G P.s q x) ∧
      ∀ (q q' : Pt N) (x x' : Pt N → Pt N), IsPureOptionMech P.G P.s q x →
        IsPureOptionMech P.G P.s q' x' → q = q' ∧ x =ᵐ[P.G] x' := by sorry

end TargetingNoTransfers
