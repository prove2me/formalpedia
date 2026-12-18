-- Prove2me | Theorems.hex_f9.hex_10.Thm_LocalDecodersFT_theorem_3_13
-- name    : LocalDecodersFT.theorem_3_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:05.110215+00:00
-- url     : https://prove2.me/theorems/f9100fab-0187-5bb4-9336-192d66317e09
-- title:
--   Theorem 3.13 — threshold scaling $\mathbb P[\mathrm{Fail}]\le(p/p^*)^{\Omega(L^\alpha)}$
-- statement:
--   Consider a translation-invariant CA decoder that, on every torus $\mathbb Z_L^D$, satisfies the standing assumptions of Section 3.2 with $L$-independent constants $a,b,\lambda,\mu$ and sparsity parameters $(\beta,\gamma,n)$. Assume $d_X=\Omega(L)$, that is, $d_X(L)\ge c_XL$ for some $c_X>0$ and all large $L$. Then there are constants $\alpha>0$, $p^*>0$, $c>0$ and $L_0$ such that for every $L\ge L_0$, every $0<p<p^*$ and every $p$-bounded noise law on the qubits,
--   $$\mathbb P[\mathrm{Fail}]\le\Big(\frac p{p^*}\Big)^{cL^\alpha}.$$
--   Here $\mathrm{Fail}$ is the event that the residual error $\Delta\zeta+N$ is not an $X$-type stabilizer.
--
--   This is the code-capacity threshold theorem for every decoder with the linear erosion properties.
--
--   **Formalization Note (standing assumption)** As in the paper (Section 3.2, p. 25), the erosion properties are assumed for every initial configuration on the finite torus. The paper calls this a simplification, since on a finite system they can fail for clusters large enough to cause a logical error, so a concrete decoder may not satisfy these hypotheses on small tori.
--
--   Differences from the source:
--   - reading: P[Fail] ≤ (p/p*)^{Ω(L^α)} → ∃ c > 0 and L₀ (chosen before p and L) with P[Fail] ≤ (p/p*)^{c L^α} for all L ≥ L₀, 0 < p < p*; reason: the uniform reading of the Ω is the strongest natural one and is what the proof gives
--   - reading: d_X = Ω(L) → ∃ c_X > 0 and L₁ with d_X(L) ≥ c_X L for all L ≥ L₁; reason: the standard meaning of Ω
--   - reading: Fail: decoding produces a non-trivial X-type logical error → the residual Δζ + N is not an X-type stabilizer; reason: under linear erosion the residual has trivial syndrome, so this is a non-trivial logical; a residual with non-trivial syndrome also counts as failure
--   - encoding: 0 < p < 1 assumed throughout (Definition 2.1) → hypothesis 0 < p; reason: the standing assumption of Definition 2.1; p < p* covers the upper bound
--   - reading: a fixed CA decoder on a finite system of linear size L satisfying the Section 3.2 assumptions with constants a, b, λ, μ → one CA rule that is a CA decoder satisfying the Section 3.2 assumptions on every torus ℤ_L^D (L ≥ 1) with the same constants a, b, λ, μ and (β, γ, n); reason: the theorem is a statement about the scaling in L, so the decoder and its constants are fixed while L varies (p. 25-26)
--   - reading: "cellular-automaton decoder" (assumptions of Section 2.1) → IsCADecoder: the rule depends only on a neighbourhood containing the site, the clock increments, defect-gated flips and syndrome consistency along trajectories, message output and flips independent of correction channels, trivial messages stay trivial; reason: these are the Section 2.1 axioms; the site belonging to its own neighbourhood is what makes "trivial messages remain trivial" and the clock rule meaningful
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Theorem 3.13, p. 26

import Mathlib
import Definitions.hex_72.hex_64.Def_LocalDecodersFT_CADecoder

open MeasureTheory

namespace LocalDecodersFT

/-- Theorem 3.13 (threshold scaling; arXiv:2609.11457v2, p. 26). Consider a translation-invariant
CA decoder that, on every torus `ℤ_L^D`, is a CA decoder satisfying the Section 3.2 standing
assumptions with `L`-independent constants `a, b, λ, μ ≥ 1` and sparsity parameters `(β, γ, n)`
(inequalities (2.2), `b_k ≥ (1 + μ) w_k`, `w₀ ≥ 1`), and assume `d_X = Ω(L)`: `d_X(L) ≥ c_X L`
for all `L ≥ L₁`. Then there exist `α > 0`, `p* > 0`, `c > 0` and `L₀` such that for every
`L ≥ L₀`, every `0 < p < p*` and every `p`-bounded noise law on `Λ_e`, the probability that
decoding produces a non-trivial `X`-type logical error satisfies
`P[Fail] ≤ (p / p*)^{c L^α}`. -/
theorem theorem_3_13 {D ne nm q : ℕ} (A : CARule D ne nm q)
    (hA : ∀ L, 0 < L → IsCADecoder A L) (a b lam mu : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hlam : 1 ≤ lam) (hmu : 1 ≤ mu)
    (hdef : ∀ L, 0 < L → A.DefectErosionWith L a)
    (hmsg : ∀ L, 0 < L → A.MessageErosionWith L b)
    (hcl : ∀ L, 0 < L → A.ClusterErosionWith L lam)
    (hdec : ∀ L, 0 < L → A.ClusterDecouplingWith L mu)
    (β γ : ℝ) (n : ℕ) (hpar : SparsityParams β γ n)
    (hbw : ∀ k, (1 + mu) * wScale β n k ≤ bScale β γ n k) (hw0 : 1 ≤ wScale β n 0)
    (cX : ℝ) (hcX : 0 < cX) (L₁ : ℕ)
    (hdX : ∀ (L : ℕ) [NeZero L], L₁ ≤ L → ∀ d : ℕ, A.code.dX (L := L) = (d : ℕ∞) → cX * L ≤ d) :
    ∃ α pstar c : ℝ, 0 < α ∧ 0 < pstar ∧ 0 < c ∧ ∃ L₀ : ℕ,
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ p : ℝ, 0 < p → p < pstar →
        ∀ μ : Measure (Qb D L ne → Bool), IsPBounded μ p →
          μ {ω | A.netCorr L (indicator (faultSet ω)) + indicator (faultSet ω) ∉ A.code.xStab}
            ≤ ENNReal.ofReal ((p / pstar) ^ (c * (L : ℝ) ^ α)) := by sorry

end LocalDecodersFT
