-- Prove2me | Theorems.hex_fd.hex_cd.Thm_StationarityTest_Faithfulness_lemma_4_6
-- name    : StationarityTest.Faithfulness.lemma_4_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-14T22:12:25.435819+00:00
-- url     : https://prove2.me/theorems/fdcd5f9a-7b46-50cd-a7fb-e19fb4db8b39
-- title:
--   Lemma 4.6 — Algorithms 1 and 2 (known $\Gamma$, $\beta d\ge1$) have circuit complexity $e^{\mathrm{poly}(\beta d)}\cdot n\cdot\mathrm{poly}(\eta^{-1},\log n,\log\delta^{-1})$
-- statement:
--   Fix $q,k,d,D\ge1$ and $c_{gr}\ge1$. There are constants $C>0$ and $K\in\mathbb N$, depending only on $(q,k,d,D,c_{gr})$, such that the following holds. Let $n\ge1$, let $\beta,\eta,\delta$ be reals with $\beta d\ge1$ (the low-temperature standing assumption of §4), $0<\eta\le1$ and $0<\delta<1$ (the inputs of Algorithm 1), and let $\Gamma\subseteq S^k_{[n]}$ be a known clause set that is $(d,D,c_{gr})$ (Definition 2.2). Then there is one learner (Algorithms 1 and 2), which may depend on $n,\Gamma,\beta,\eta,\delta$ but not on the coefficients, acting on copies of an $n$-site state of $q$ qubits per site and writing one dyadic estimate $g_\gamma$ for each $\gamma\in\Gamma$, such that
--
--   1. it uses at most $C\,e^{C(1+\beta)^K}\,\eta^{-2}\big(1+\log\frac{n}{\delta\eta}\big)\big(1+\log\frac1\eta\big)^D$ copies (Lemma 4.4, (97));
--   2. its quantum and classical circuit complexity — quantum gates over $\{H,T,\mathrm{CNOT}\}$, ancilla preparations and classical Boolean gates — is at most
--   $$C\,e^{C(1+\beta)^K}\cdot n\cdot\big(1+\eta^{-1}+\log n+\log\tfrac1\delta\big)^K;$$
--   3. for every Hamiltonian $H=\sum_{\gamma\in\Gamma}h_\gamma P_\gamma$ with $|h_\gamma|\le1$, run on copies of the Gibbs state $\rho_H=e^{-\beta H}/\operatorname{tr}e^{-\beta H}$, with probability at least $1-\delta$ every estimate satisfies $|g_\gamma-h_\gamma|\le\eta$.
--
--   The content of the lemma is the second clause: the circuit size is linear in $n$, with only an $e^{\mathrm{poly}(\beta d)}$ dependence on the temperature, which neither the published Theorem 4.1 (time $C(nN)^K$) nor Theorem 5.1 (time $n^{C(1+\beta)^K}$) gives.
--
--   Differences from the source:
--   - reading: "the circuit complexity of Algorithms 1 and 2" (a property of named algorithms) → existence of one learner that has the copy bound (97) of Lemma 4.4, the circuit-complexity bound of Lemma 4.6 and the success guarantee of Theorem 4.1 together; reason: Algorithms 1 and 2 are defined by these resources and this guarantee, and a time bound for an existentially quantified learner without them is satisfied by the empty learner.
--   - reading: "quantum and classical circuit complexity" → `GibbsLearner.time`, the number of quantum gates over {H, T, CNOT}, ancilla preparations and Boolean gates of one nonuniform learner fixed per (n, Γ, β, η, δ), adaptivity carried by Boolean control bits on template gates; reason: the paper counts the circuit size and names no machine model; the cost of constructing the circuits is not counted, and the paper claims no generator.
--   - reading: e^{poly(βd)} · n · poly(η⁻¹, log n, log δ⁻¹) with d fixed, and (97)'s e^{poly(βd)} · O(η⁻² log(n/(δη)) log^D η⁻¹) → C e^{C(1+β)^K} · n · (1 + η⁻¹ + log n + log(1/δ))^K and C e^{C(1+β)^K} η⁻² (1 + log(n/(δη))) (1 + log(1/η))^D, with one pair C, K uniform in n, β, η, δ, Γ; reason: the paper's asymptotic notation with the fixed parameters absorbed (p.23); the additive 1s keep the bounds meaningful where a logarithm vanishes (n = 1, η → 1), the base mission's reading.
--   - reading: the standing assumption, printed "β·d ≥ 1" (p.20) and "α := βd ≥ 1" (Remark 4.5) but "β > d⁻¹" in Lemma 4.4 → hypothesis 1 ≤ d·β; reason: Lemma 4.6 is proved under §4's standing assumption; the non-strict form is the section's own and covers both printings.
--   - reading: Theorem 4.1 takes η ∈ (0, 1), Algorithm 1 requires "accuracy 0 < η ≤ 1" (p.23) → 0 < η ≤ 1; reason: Lemma 4.6 is a statement about Algorithms 1 and 2, whose input range includes η = 1; the Lean range contains both printings.
--   - encoding: q, k, d, D, c_gr "fixed constants" (p.23) with the ranges of Definition 2.2, sites [n] → Fin n, estimates written as signed dyadic bit blocks read by `decodeBlocks` along Γ.equivFin; reason: Lean conventions of the base mission; no instance changes.
-- source:
--   Bergamaschi, The stationarity test, arXiv:2610.01074 (held file sha256 0b7e46fb…), Lemma 4.6, p.27 (pdf p.27), proof p.28; standing assumption βd ≥ 1, p.20; Lemma 4.4, (97), and Remark 4.5, p.27; Algorithms 1–2, pp.23–24

import Definitions.hex_d3.hex_95.Def_StationarityTest_Geometry
import Definitions.hex_70.hex_f6.Def_StationarityTest_Learner

namespace StationarityTest.Faithfulness

/-- **Lemma 4.6 (Time complexity)**, p.27 (proof p.28) (Bergamaschi, *The stationarity test*,
arXiv:2610.01074, held file sha256 0b7e46fb…): "The quantum and classical circuit complexity of
Algorithms 1 and 2 is `e^{poly(βd)} · n · poly(η⁻¹, log n, log δ⁻¹)`." Algorithms 1 and 2
(pp.23–24) are the known-`Γ` learner of Theorem 4.1: from copies of `ρ_H` they return
`G = Σ_{γ∈Γ} g_γ P_γ` with `max_{γ∈Γ} |g_γ − h_γ| ≤ η` with probability `≥ 1 − δ`, using the
`N_samp = e^{poly(βd)} · O(η⁻² · log(n/(δη)) · log^D η⁻¹)` copies of Lemma 4.4, (97), p.27.

**Formalization Note.**
* Fixed parameters. `q, k, d, D ≥ 1` and `c_gr ≥ 1` are fixed constants (p.23: "we treat the
  Hamiltonian parameters d, D, c_gr, q, k as fixed constants"), so the quantifiers are
  `∀ q k d D c_gr ∃ C > 0, K`, then `∀ n ≥ 1, β, η, δ` and every clause set `Γ ⊆ S^k_[n]`
  satisfying the `(d, D, c_gr)` condition (Definition 2.2, published `IsDDcgr`); `C, K` never
  depend on `n, β, η, δ, Γ`.
* Low temperature. `β · d ≥ 1` is §4's standing assumption ("Henceforth we assume β·d ≥ 1",
  p.20; Lemma 4.4 "Assume β > d⁻¹"; Remark 4.5 "α := βd ≥ 1"), under which the lemma is proved.
  It implies `β > 0`.
* Accuracy and failure probability. `0 < η ≤ 1` and `0 < δ < 1`, the inputs Algorithm 1 requires
  (p.23: "accuracy 0 < η ≤ 1, failure probability 0 < δ < 1"); this contains Theorem 4.1's
  `η ∈ (0, 1)`.
* Algorithms 1 and 2. A time bound alone holds for the trivial learner, so "Algorithms 1 and 2"
  is read, as in the published Theorem 5.1 and Supplement Theorem 4.1, as one learner (the
  published `GibbsLearner`), which may depend on `(n, Γ, β, η, δ)` but is fixed before the
  coefficients `h` (`|h_γ| ≤ 1`, (21)), and which has the resources and the guarantee of these
  algorithms: (i) Lemma 4.4's copies (97), (ii) Lemma 4.6's circuit complexity, and (iii) with
  probability `≥ 1 − δ` on copies of `ρ_H = gibbs β (ham Γ h)` every output estimate `g_γ`
  (block `γ` of the output bits, a dyadic number read by `decodeBlocks` along `Γ.equivFin`)
  satisfies `|g_γ − h_γ| ≤ η`.
* What is counted. "Quantum and classical circuit complexity" is `GibbsLearner.time`: the number
  of quantum gates over `{H, T, CNOT}`, ancilla preparations and classical Boolean gates (those
  computing the control bits from earlier outcomes, and the output circuit). The learner is
  nonuniform, fixed per `(n, Γ, β, η, δ)`; the cost of constructing it is not counted (the paper
  proves a circuit size and claims no generator). Adaptivity to the current guess `G^(r)` is
  carried by Boolean control bits on fixed template gates, which `time` charges.
* Readings. `e^{poly(βd)}` with `d` fixed is `e^{C(1+β)^K}`; `poly(η⁻¹, log n, log δ⁻¹)` is
  `(1 + η⁻¹ + log n + log(1/δ))^K`, with the factor `n` kept linear and outside; in (97)
  `log^D η⁻¹ ↦ (1 + log(1/η))^D` and `log(n/(δη)) ↦ 1 + log(n/(δη))` (the base mission's
  readings); one constant `C` serves every `O(·)` and `poly`. -/
theorem lemma_4_6 : ∀ q k d D : ℕ, 1 ≤ q → 1 ≤ k → 1 ≤ d → 1 ≤ D →
    ∀ cgr : ℝ, 1 ≤ cgr →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ,
    ∀ n : ℕ, 1 ≤ n → ∀ β η δ : ℝ, 1 ≤ (d : ℝ) * β → 0 < η → η ≤ 1 → 0 < δ → δ < 1 →
    ∀ Γ : Finset (KLocal n q k), IsDDcgr d D cgr Γ →
    ∃ len wp : ℕ, ∃ L : GibbsLearner (n * q) (Γ.card * (len + 1)),
      (L.copiesUsed : ℝ) ≤ C * Real.exp (C * (1 + β) ^ K) * (η⁻¹) ^ 2 *
        (1 + Real.log (n / (δ * η))) * (1 + Real.log (1 / η)) ^ D ∧
      (L.time : ℝ) ≤ C * Real.exp (C * (1 + β) ^ K) * (n : ℝ) *
        (1 + η⁻¹ + Real.log n + Real.log (1 / δ)) ^ K ∧
      ∀ h : KLocal n q k → ℝ, (∀ γ ∈ Γ, |h γ| ≤ 1) →
        1 - δ ≤ L.successProb (gibbs β (ham Γ h)) (fun x =>
          ∀ γ : ↥Γ, |decodeBlocks Γ.equivFin len wp x γ - h γ| ≤ η) := by sorry

end StationarityTest.Faithfulness
