-- Prove2me | Theorems.hex_e3.hex_e2.Thm_StochOptCoupling_lemma_6
-- name    : StochOptCoupling.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:20.404529+00:00
-- url     : https://prove2.me/theorems/e3e240bc-404d-565a-8b00-7cbcea6ddf61
-- title:
--   Lemma 6 — properties (a)-(e) of the operators Φ and Ψ
-- statement:
--   Let $X$ be compact Polish. The operators $\Phi$ and $\Psi$ have the following properties.
--
--   (a) Both are decreasing for set inclusion. If $C\subseteq C'\subseteq C_0$ then $\Psi(C')\subseteq\Psi(C)$, and if $\mathcal P\subseteq\mathcal P'\subseteq\mathcal P_0$ then $\Phi(\mathcal P')\subseteq\Phi(\mathcal P)$.
--   (b) If $C\subseteq C_0$ admits continuous approximations from below, then $\Psi(C)\subseteq\mathcal P_0$ is convex, rectangular and composition-closed, and has a closed graph.
--   (c) For $\mathcal P\subseteq\mathcal P_0$, $\Phi(\mathcal P)$ is a max-closed convex cone. It contains $1$ and $-1$, is closed under bounded increasing pointwise limits, and $\Phi(\mathcal P)\cap C(X)$ is sup-norm closed.
--   (d) $C\subseteq\Phi(\Psi(C))$ for $C\subseteq C_0$.
--   (e) $\mathcal P\subseteq\Psi(\Phi(\mathcal P))$ for $\mathcal P\subseteq\mathcal P_0$.
--
--   Differences from the source:
--   - generalization: X = Δ(Ω) with Ω compact Polish (Section 4, p. 23) → an arbitrary compact Polish space X; reason: Δ(Ω) is compact Polish, and the statement and proof never use its simplex structure; taking X = Δ(Ω) recovers the paper's statement
--   - encoding: sets of kernels P ⊆ 𝒫₀, convexity of P → Set (Kernel X X) with membership in 𝒫₀ stated as IsMarkovKernel; convexity of the kernel set is pointwise mixing x ↦ t P(·|x) + (1 − t) Q(·|x); reason: same objects
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Lemma 6, p. 55 (PDF 55)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_3b.hex_bf.Def_StochOptCoupling_BlackwellPairs

open MeasureTheory ProbabilityTheory Filter Topology

namespace StochOptCoupling

/-- **Lemma 6** (arXiv:2603.11448v1, Lemma 6, p. 55). Properties of `Φ` and `Ψ`:
(a) `Φ` and `Ψ` are decreasing for set inclusion;
(b) if `C ⊆ C₀` admits continuous approximations from below, `Ψ(C)` is convex, rectangular,
composition-closed and has a closed graph;
(c) for `Ps ⊆ 𝒫₀`, `Φ(Ps)` is a max-closed convex cone containing `1` and `-1`, closed under bounded
increasing pointwise limits, with `Φ(Ps) ∩ C(X)` sup-norm closed;
(d) `C ⊆ Φ(Ψ(C))` for `C ⊆ C₀`; (e) `Ps ⊆ Ψ(Φ(Ps))` for `Ps ⊆ 𝒫₀`. -/
theorem lemma_6 {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    -- (a)
    ((∀ C C' : Set (X → ℝ), (∀ g ∈ C', IsBddLSC g) → C ⊆ C' → Psi C' ⊆ Psi C) ∧
      (∀ Ps Ps' : Set (Kernel X X), (∀ P ∈ Ps', IsMarkovKernel P) → Ps ⊆ Ps' →
        Phi Ps' ⊆ Phi Ps)) ∧
    -- (b)
    (∀ C : Set (X → ℝ), (∀ g ∈ C, IsBddLSC g) → AdmitsContApproxBelow C →
      KernelSetConvex (Psi C) ∧ IsRectangular (Psi C) ∧ CompositionClosed (Psi C) ∧
        HasClosedGraph (Psi C)) ∧
    -- (c)
    (∀ Ps : Set (Kernel X X), (∀ P ∈ Ps, IsMarkovKernel P) →
      MaxClosed (Phi Ps) ∧
      (∀ g ∈ Phi Ps, ∀ h ∈ Phi Ps, g + h ∈ Phi Ps) ∧
      (∀ g ∈ Phi Ps, ∀ c : ℝ, 0 ≤ c → c • g ∈ Phi Ps) ∧
      (fun _ => (1 : ℝ)) ∈ Phi Ps ∧ (fun _ => (-1 : ℝ)) ∈ Phi Ps ∧
      (∀ (u : ℕ → X → ℝ) (g : X → ℝ), (∀ n, u n ∈ Phi Ps) → Monotone u →
        (∃ B : ℝ, ∀ x, |g x| ≤ B) → (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (g x))) →
          g ∈ Phi Ps) ∧
      (∀ (u : ℕ → X → ℝ) (g : X → ℝ), (∀ n, u n ∈ Phi Ps ∧ Continuous (u n)) →
        TendstoUniformly u g atTop → g ∈ Phi Ps)) ∧
    -- (d)
    (∀ C : Set (X → ℝ), (∀ g ∈ C, IsBddLSC g) → C ⊆ Phi (Psi C)) ∧
    -- (e)
    (∀ Ps : Set (Kernel X X), (∀ P ∈ Ps, IsMarkovKernel P) → Ps ⊆ Psi (Phi Ps)) := by sorry

end StochOptCoupling
