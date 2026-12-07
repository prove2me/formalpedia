-- Prove2me | Theorems.hex_f4.hex_e6.Thm_OpCharQT_theorem_14
-- name    : OpCharQT.theorem_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:02.54317+00:00
-- url     : https://prove2.me/theorems/f4e61857-477b-56f8-80d9-576a3ddcefc0
-- title:
--   Theorem 14: the effective objects still satisfy Condition 1 (corrected: App. IX B regularity of $G$)
-- statement:
--   Throughout, $(V_A, W)$ are finite-dimensional real spaces, $W=V_B^*$ being the space of Bob's unnormalized states; a bipartite state $\rho$ is recorded as $\hat\rho:V_A\to W$, $e\mapsto\rho(e\otimes\cdot)$, and Erwin's effects as $\hat\phi^{(r)}_\mu:W\to V_A$. The **standing hypotheses** are: $G$ is a GPT (Sec. I A) with the two regularity conditions of App. IX B ($D(2)$ closed, $1\otimes 1$ in the relative interior of $P(2)$); the instance lies in $G$ (Alice's and Bob's effects $e_s,f_t$ are effects of $G$, Erwin's effects form measurements, $\rho\in S(2)$); $G$ contains the GPT closure of the experiment's data; $\theta\in(0,\pi/4]$; and Condition 1 holds in the form of Eq. (8).
--
--   Let $\hat\rho^{-1}$ be the inverse of $\hat\rho$, $P$ an idempotent of a minimal right ideal of $\bar S$, $m$ the Haar measure of $\ker\vartheta\subseteq G_P$, $\Pi_\varphi=\int g\,dm(g)$ and $\Pi_\pi=\hat\rho^{-1}\Pi_\varphi\hat\rho$. Then the restricted objects
--   $$A_\nu\mapsto\Pi_\pi A_\nu,\quad B_\alpha\mapsto\Pi_\varphi^tB_\alpha,\quad\hat\rho\mapsto\Pi_\varphi\hat\rho\Pi_\pi,\quad\hat\phi^{(r)}_\mu\mapsto\Pi_\pi\hat\phi^{(r)}_\mu\Pi_\varphi$$
--   also satisfy Condition 1 (in the form Eq. (8), with the teleportation maps and probabilities computed from the restricted objects).
--
--   The GPT closure of these restricted objects is the **effective GPT**, the object characterized in Theorem 19.
--
--   Differences from the source:
--   - correction: S(2) is compact for every GPT (App. IX B lemma), used by the proof → hypothesis G.AppBRegular: D(2) is closed and 1 ⊗ 1 lies in the relative interior of P(2); reason: the App. IX B proof assumes both "by definition", but Sec. I A gives neither at n = 2; without them S(2) need not be compact (see the App. IX B lemma item for counterexamples); excluded: GPTs with a non-closed D(2) or a unit on the relative boundary of P(2)
--   - reading: the theory is (contains) the GPT closure of the experiment's states and effects, Algorithm 1 of [13] without symmetrization → hypothesis I.closure.Sub G, the closure being the least family of closed convex cones that contains the data and is closed under tensor products, partial contractions, entanglement swapping and dual swapping; reason: Algorithm 1 of [13] (arXiv:2405.13819v4, p. 4) checks exactly these closure properties of given cones; a construction that turns data into a GPT containing it (closed effect cones, Sec. I A) is the least family passing the checks
--   - reading: Condition 1 (correlation matrices conditioned on the outcomes) → Condition 1 in the unconditional form Eq. (8), Λ^(ζ)_µ ρ̂(A_ν)(B_α) = p(µ|ζ)(C^(ζ)_µ)_να; reason: the conditioned correlation is undefined when p(µ|ζ) = 0; Eq. (8) is the form all proofs use
--   - reading: ρ̂ assumed invertible "without loss of generality", Π_π := ρ̂^{-1} Π_φ ρ̂ → a two-sided inverse ρinv of ρ̂ is given, Π_π := ρinv Π_φ ρ̂; reason: standing assumption of the paper after Lemma 7; the inverse is unique when it exists
--   - generalization: a GPT on one space V, both parties using P(1) ⊆ V and D(1) (Sec. I A) → separate local spaces and cones for Alice (effects in V_A) and Bob (states in W = V_B*, effects in W*); reason: Lemma 7 already restricts Alice and Bob to different spaces; the one-space GPT is the case W = V*, Bob's cones being the images of Alice's
--   - encoding: effect and state cones P(n), D(n) for every n → only the levels n = 1, 2, with bipartite states as maps ρ̂ : V_A → W and bipartite effects as maps ϕ̂ : W → V_A, paired by tr(ρ̂ϕ̂); reason: every object of the paper is bipartite (Sec. I A 1); (V_A ⊗ V_B)* ≅ Hom(V_A, V_B*) and V_B ⊗ V_A ≅ Hom(V_B*, V_A) canonically
--   - reading: one idempotent P of a minimal right ideal is fixed ("the final result will not depend on which one has been chosen") → the statement holds for every idempotent P of every minimal right ideal of S̄; reason: the paper's remark that the result does not depend on the choice
--   - encoding: m the (normalized) Haar measure on ker ϑ → any probability measure on End(W) that is concentrated on ker ϑ and invariant under left multiplication by every element of ker ϑ; reason: these properties characterize the unique normalized Haar measure of the compact group ker ϑ (identity P)
--   - reading: "We will refer to the GPT closure of the restricted objects above as the effective GPT" → not part of the claim; it is the definition effectiveGPT; reason: a definition, stated in the definition module
--   - reading: "also satisfy Condition 1" → Condition 1 (Eq. (8)) of the restricted instance; the measurement condition is not part of it; reason: Condition 1 consists of items 1 and 2 only
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Theorem 14, p. 9

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic
import Definitions.hex_99.hex_30.Def_OpCharQT_GPT
import Definitions.hex_58.hex_2d.Def_OpCharQT_Experiment
import Definitions.hex_bd.hex_ae.Def_OpCharQT_Semigroup

set_option autoImplicit false

namespace OpCharQT

/-- Theorem 14 (arXiv:2610.03694v2, p. 9). Under the standing hypotheses, with `ρinv = ρ̂⁻¹`, `P`
an idempotent of a minimal right ideal of `S̄`, `m` the Haar measure of `ker ϑ ⊆ G_P`,
`Π_φ = ∫ g dm` and `Π_π = ρ̂⁻¹ Π_φ ρ̂`, the restricted objects `A_ν ↦ Π_π A_ν`,
`B_α ↦ Π_φᵗ B_α`, `ρ̂ ↦ Π_φ ρ̂ Π_π`, `ϕ̂⁽ʳ⁾_μ ↦ Π_π ϕ̂⁽ʳ⁾_μ Π_φ` also satisfy Condition 1. -/
theorem theorem_14 {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (G : Theory VA W) (hG : G.IsGPT) (hreg : G.AppBRegular)
    (I : Instance VA W) (hI : I.InGPT G) (hcl : I.closure.Sub G)
    (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hC : I.Condition1)
    (ρinv : W →L[ℝ] VA)
    (hρinv : I.ρ.comp ρinv = ContinuousLinearMap.id ℝ W ∧
      ρinv.comp I.ρ = ContinuousLinearMap.id ℝ VA)
    (P : W →L[ℝ] W) (hP : IsMinIdempotent I.Sbar P)
    (m : MeasureTheory.Measure (W →L[ℝ] W)) (hm : Instance.IsHaarProb (I.kerTheta P) m) :
    (I.effective ρinv m).Condition1 := by sorry

end OpCharQT
