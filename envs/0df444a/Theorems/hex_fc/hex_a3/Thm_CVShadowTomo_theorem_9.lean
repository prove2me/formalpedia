-- Prove2me | Theorems.hex_fc.hex_a3.Thm_CVShadowTomo_theorem_9
-- name    : CVShadowTomo.theorem_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:43:33.385263+00:00
-- url     : https://prove2.me/theorems/fca378a6-2e3d-5a8d-ae02-5c015eed1df0
-- title:
--   Theorem 9 — homodyne CV classical shadows: sample counts (86), (89) for all regions $|A|\le r$ and $L$ observables (corrected: factor $\tfrac12$ in the homodyne estimator (84))
-- statement:
--   CV classical shadows via local homodyne detection. Let $\rho$ be a state of $m\ge1$ modes, $r\in\mathbb N$, $0\le\alpha<n$, $\epsilon>0$ and $\delta\in(0,1)$, with $E_r^{(n)}=\max_{|A|\le r}\operatorname{Tr}(\rho_AH_r^n)<\infty$; let $E_r^{(\alpha)}=\max_{|A|\le r}\operatorname{Tr}(\rho_AH_r^\alpha)$ and $M=\lceil(4E_r^{(n)}/\epsilon)^{2/(n-\alpha)}\rceil$ (87). In each round the angles $\theta_j$ are independent and uniform on $[-\pi,\pi]$ and every mode $j$ is measured in the quadrature $Q_j$ with $e^{-iyQ_j}=\mathcal D(-yS_j(1,0)^\intercal)$, $S_j=R_{\theta_j}$; $\hat\rho_A(M)$ is the estimator (84) with the factor $\tfrac12$, $\sigma_A^{(N)}(M)$ the average of $N$ independent rounds, and $\Sigma_r^{(\alpha)}(M)$ the constant (85).
--   1. If $N\ge\frac{(M+1)^{2r}}{3\epsilon^2}\{24\Sigma_r^{(\alpha)}(M)^2+4(\Sigma_r^{(\alpha)}(M)+E_r^{(\alpha)})\epsilon\}\log\frac{2[m(M+1)]^r}{\delta}$ (86), then with probability at least $1-\delta$, $\|\sigma_A^{(N)}(M)-\rho_A\|_1^{(\alpha)}\le\epsilon$ (88) for every region $A$ with $|A|\le r$.
--   2. If $N\ge\frac{(M+1)^{2r}}{3\epsilon^2}\{24\Sigma_r^{(\alpha)}(M)^2+4(\Sigma_r^{(\alpha)}(M)+E_r^{(\alpha)})\epsilon\}\log\frac{2L(M+1)^r}{\delta}$ (89), then for every family of $L$ observables $O_j$ on regions $A_j$ of size at most $r$ with $\|H_r^{-\alpha/2}O_jH_r^{-\alpha/2}\|_\infty\le1$, with probability at least $1-\delta$, $\max_j|\operatorname{Tr}[O_j(\sigma_{A_j}^{(N)}(M)-\rho_{A_j})]|\le\epsilon$ (90).
--
--   Differences from the source:
--   - correction: ρ̂_j(M)_{n1,n2} = ∫ dy |y| e^{−i(y,0)S_j^{−⊺}ΩS_jx_j} χ_{|n2⟩⟨n1|}(S_j(y,0)^⊺) (84)/(93), y over ℝ → ½ ∫_ℝ dy |y| e^{−iyq_j} χ_{|n2⟩⟨n1|}(S_j(y,0)^⊺), the printed integrand and range with the factor ½ (`homEntry`); reason: the paper asserts E[ρ̂_A(M)] = 𝒫_M(ρ_A) (p. 14, after (93); from Lemma 6). With θ_j uniform on [−π, π] (density 1/(2π)) the pair (θ, y) ↦ y(cos θ, sin θ) covers ℝ² twice when y ranges over ℝ, so the printed (84) has E[ρ̂_j(M)_{n1,n2}] = 2⟨n1|ρ_j|n2⟩ and σ_A^{(N)}(M) → 2^{|A|}𝒫_M(ρ_A): the printed statement fails (e.g. ρ = |0⟩⟨0|, |A| = 1: σ → 2|0⟩⟨0| for every M, error → 1). The factor 2 enters through the distributional limit χ_ρ̂j(u_j) → 2π‖u_j‖δ((S_ju_j)_2)e^{…} (p. 14): the identity ∫dθ/(2π) e^{−½‖T_sR_θu‖²}/f_{μ,T}(u) = 1 (definition (55)) forces the weight π‖u‖δ, and the paper prints √2π‖u‖δ for the same limit on p. 4. With the factor ½ the polar integral covers ℝ² once in effect, Plancherel (34) gives E = ⟨n1|ρ_A|n2⟩ exactly, and the estimator matrix is Hermitian. Excluded cases: none (only the normalisation of the estimator changes)
--   - reading: homodyne round: θ_j uniform on [−π, π], rotation U_S, “homodyne measurement along the position axis”, defined only as the s → ∞ limit of the Gaussian protocol with T_s = diag(e^{−s}, e^{s}) (pp. 12-14); the estimator reads the outcome through the phase e^{−i(y,0)S_j^{−⊺}ΩS_jx_j} (84) → θ ~ `angleLaw` (independent uniform on [−π, π]); the outcome q ∈ ℝ^m has the law κ θ of the commuting quadratures Q_j with e^{−iyQ_j} = D(−y S_j(1,0)^⊺), characterized by E[e^{iΣ_j t_j q_j}] = χ_ρ(Σ_j t_j S_j(1,0)^⊺) for all t (`IsHomodyneKernel`, κ a Markov kernel); the phase of (84) is e^{−i y q_j}; reason: the paper gives no finite-s outcome model in the limit; this is the quadrature that the phase of (84) reads off, with the same rotation S_j that (84) applies to (y,0); by Lévy’s theorem the condition determines κ θ, and with it E[ρ̂_A(M)] = 𝒫_M(ρ_A), as the paper asserts after (93)
--   - encoding: operators on ℋ_m = L²(ℝ^m), trace class 𝒯₁, trace norm ‖·‖₁, states 𝒟(ℋ_m) → Fock-basis coefficient arrays on ℓ²(ℕ^m) (`Op`), the published nuclear trace class, `traceSize` (valued in [0, ∞], = ∞ off the trace class) and `State` (Dependency50.P33); reason: the Fock basis {|n⟩} is an orthonormal basis of L²(ℝ^m) (p. 6); the same operators, norms and states
--   - encoding: D(x) = e^{−ix^⊺ΩR} (20), characteristic function χ_Z(x) = Tr[Z D(x)] (28), block ordering R = (X_1..X_m, P_1..P_m) → Fock coefficients ⟨n|D(x)|n′⟩ = Π_j displacementMatrix(α_j(x))(n_j, n′_j) with α_j(x) = (x_j + i x_{j+m})/√2 (published Dependency50.P39 single-mode ⟨k|exp(z a† − z̄ a)|l⟩); χ_Z(x) = Σ_n Σ_k ⟨n|Z|k⟩⟨k|D(x)|n⟩; reason: this is (22) of the paper; phase-space points are functions on `ι ⊕ ι` with `inl j` = x_j, `inr j` = x_{j+m}; no other convention is involved
--   - reading: “for any region A of size |A| ≤ r … with probability at least 1 − δ” → the failure event ∃A, |A| ≤ r, with error > ε has probability (outer measure of the product law) at most δ; reason: the quantifier order is ambiguous; the proof’s union bound (95) gives the simultaneous event, which implies the per-region reading; bounding the failure probability is the same statement for measurable events
--   - reading: E_r^{(α)} (used in (86), (89), (102), (104), never defined); H_r on a region with |A| < r → E_r^{(α)} = max_{|A|≤r} Tr(ρ_A H_A^α) and H_A = I + N_A on the modes of A (`momentMax`, `moment` in [0, ∞]); reason: the proof (p. 14) bounds ‖H_r^{α/2}𝒫_M(ρ_A)H_r^{α/2}‖_∞ ≤ E_r^{(α)}, which is this quantity; H acts on the modes of the region
--   - reading: L observables O_j (possibly unbounded) on regions A_j with ‖H_r^{−α/2}O_jH_r^{−α/2}‖_∞ ≤ 1, and Tr[O_j X] → Hermitian contractions B_j = H^{−α/2}O_jH^{−α/2} (`IsHermitianOp`, `IsContraction`), O_j = H^{α/2}B_jH^{α/2}, and Tr[O_jX] := Tr[B_j H^{α/2}XH^{α/2}] (`obsPair`); reason: the duality pairing used in the proofs of Proposition 8 and Theorems 9, 11 (p. 11); quantifying over B_j is quantifying over the admissible O_j
--   - encoding: an m-mode system (m implicit, ≥ 1) → hypothesis 1 ≤ m; reason: for m = 0 the factor log(2[m(M+1)]^r/δ) is log 0, undefined; the hypothesis only excludes this undefined case
-- source:
--   S. Becker, N. Datta, L. Lami and C. Rouzé, Classical shadow tomography for continuous variables quantum systems, arXiv:2211.07578v2, Theorem 9, p. 13

import Mathlib
import Definitions.hex_ca.hex_2d.Def_CVShadowTomo_Estimators

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace CVShadowTomo

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)

/-- Theorem 9 (arXiv:2211.07578v2, p. 13; corrected: the homodyne estimator (84) carries the factor
`½` in front of its integral over `y ∈ ℝ`). CV classical shadows via local homodyne detection. Let `ρ` be a state of `m ≥ 1`
modes, `r ∈ ℕ`, `0 ≤ α < n`, `ε > 0`, `δ ∈ (0, 1)`, with `E_r^{(n)} = max_{|A|≤r} Tr(ρ_A H^n) < ∞`
and `E_r^{(α)} = max_{|A|≤r} Tr(ρ_A H^α)`, and let `M = ⌈(4E_r^{(n)}/ε)^{2/(n−α)}⌉` (87). Each
round draws independent uniform angles `θ_j ∈ [−π, π]` and measures, on every mode `j`, the
quadrature read off by the estimator (`κ`, see `IsHomodyneKernel`); `σ_A^{(N)}(M)` is the
average of `N` independent rounds of the estimator (84), and `Σ_r^{(α)}(M)` is (85).
* If `N` satisfies (86), then with probability at least `1 − δ`, every region `A` with `|A| ≤ r`
  has `‖σ_A^{(N)}(M) − ρ_A‖₁^{(α)} ≤ ε` (88).
* If `N` satisfies (89), then for every family of `L` observables `O_j = H^{α/2} B_j H^{α/2}` on
  regions `A_j` with `|A_j| ≤ r` and `‖H^{−α/2} O_j H^{−α/2}‖_∞ = ‖B_j‖_∞ ≤ 1`, with probability at
  least `1 − δ`, `max_j |Tr[O_j(σ_{A_j}^{(N)}(M) − ρ_{A_j})]| ≤ ε` (90).
Both are stated as: the probability of the complementary (failure) event is at most `δ`. -/
theorem theorem_9 {m : ℕ} (hm : 1 ≤ m) (r : ℕ) (ρ : State (Occ (Fin m)))
    (κ : Kernel (Fin m → ℝ) (Fin m → ℝ)) [IsMarkovKernel κ]
    (hκ : IsHomodyneKernel ρ.coefficients κ)
    (α n ε δ : ℝ) (hα : 0 ≤ α) (hαn : α < n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hE : momentMax ρ.coefficients r n < ⊤) :
    (∀ N : ℕ,
      sampleBound (mHom (momentMax ρ.coefficients r n).toReal ε n α) r ε
          (sigmaHom α r (mHom (momentMax ρ.coefficients r n).toReal ε n α))
          (momentMax ρ.coefficients r α).toReal
          (2 * ((m : ℝ) * ((mHom (momentMax ρ.coefficients r n).toReal ε n α : ℝ) + 1)) ^ r) δ
        ≤ N →
      Measure.pi (fun _ : Fin N => homodyneLaw κ)
        {ω | ∃ A : Finset (Fin m), A.card ≤ r ∧
          ENNReal.ofReal ε <
            wNorm α (homSigma (mHom (momentMax ρ.coefficients r n).toReal ε n α) A ω -
              reduce A ρ.coefficients)} ≤ ENNReal.ofReal δ) ∧
    (∀ (L : ℕ) (A : Fin L → Finset (Fin m)) (B : (j : Fin L) → Op (A j)),
      (∀ j, (A j).card ≤ r) → (∀ j, IsHermitianOp (B j) ∧ IsContraction (B j)) →
      ∀ N : ℕ,
        sampleBound (mHom (momentMax ρ.coefficients r n).toReal ε n α) r ε
            (sigmaHom α r (mHom (momentMax ρ.coefficients r n).toReal ε n α))
            (momentMax ρ.coefficients r α).toReal
            (2 * (L : ℝ) * ((mHom (momentMax ρ.coefficients r n).toReal ε n α : ℝ) + 1) ^ r) δ
          ≤ N →
        Measure.pi (fun _ : Fin N => homodyneLaw κ)
          {ω | ∃ j : Fin L, ε < ‖obsPair α (B j)
              (homSigma (mHom (momentMax ρ.coefficients r n).toReal ε n α) (A j) ω -
                reduce (A j) ρ.coefficients)‖} ≤ ENNReal.ofReal δ) := by sorry

end CVShadowTomo
