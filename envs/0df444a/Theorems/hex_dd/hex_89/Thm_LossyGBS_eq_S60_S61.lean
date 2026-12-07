-- Prove2me | Theorems.hex_dd.hex_89.Thm_LossyGBS_eq_S60_S61
-- name    : LossyGBS.eq_S60_S61
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:33.576463+00:00
-- url     : https://prove2.me/theorems/dd896541-6c9d-5285-98fb-460991729495
-- title:
--   Eqs. (S60)–(S61) — exact sampling of the first $j_*$ pair sectors: TV bound and expected endpoint proposals
-- statement:
--   Let $M=N\ge1$, let $U\in\mathbb C^{N\times N}$ be unitary with $W=UU^T$, and let $r>0$. Put $\alpha=N/2$, $\tau=\eta m_0/(1+\eta n_0)$, $q=\tau^2$, $g=\eta n_0(1-\eta)/(1+\eta n_0)$ and $G=1+g$. Let $0\le\eta\le1$, let $j_*\in\mathbb N$, put $M_j=(2j-1)!!$, and let $p_j=\Pr(J=j)$.
--
--   1. **(S58)** For $|b|=2j$, the independent-pair endpoint law is $q_j(b)=\frac{j!}{\alpha^j}\frac{\operatorname{haf}(|W_b|^{\circ2})}{b!}$.
--   2. **Cauchy–Schwarz.** For $|b|=2j$, $|\operatorname{haf}W_b|^2\le M_j\operatorname{haf}(|W_b|^{\circ2})$.
--   3. **(S59)** With the acceptance probability $a_j(b)=|\operatorname{haf}W_b|^2/(M_j\operatorname{haf}(|W_b|^{\circ2}))$,
--   $$R_j=(\mathbb E_{q_j}a_j)^{-1}=\frac{M_j\alpha^j}{(\alpha)_j}\le M_j .$$
--   4. **(S60)**
--   $$\mathrm{TV}(P,Q^{(j_*)})\le1-(1-q)^\alpha\sum_{j=0}^{j_*}\frac{(\alpha)_jq^j}{j!}.$$
--   5. **(S61)**
--   $$\mathbb E[\text{endpoint proposals}]=1+\sum_{j=2}^{j_*}p_j(R_j-1).$$
--
--   For fixed $j_*$ the expected cost is polynomial. The largest hafnian has size $2j_*\times2j_*$.
--
--   Differences from the source:
--   - encoding: P_{η,V}: PNR law of N squeezed vacua and M − N vacua after uniform loss η and the interferometer V → countLaw (gaussState (I/2 + K₀)): the diagonal of the centered Gaussian density operator on ℓ²(ℕ^M) with covariance I/2 + K₀ (BosonicLearn.IsGaussianState, grouped quadratures, vacuum I/2), selected by choice; reason: Eq. (8): the lossy GBS state is exactly this Gaussian state, and a Gaussian state is determined by its characteristic function, so the choice is unique
--   - encoding: TV(P, Q) = ½ ∑ₙ |P(n) − Q(n)| (a real number) → tvDist P Q = (∑ₙ ofReal |P n − Q n|)/2 in [0, ∞]; reason: same value for probability laws; the extended sum has no summability default that could make it vanish
--   - encoding: M = N inputs, α = N/2 (N not restricted) → 0 < N; reason: excludes only the empty system, where NB(0, ·) and the endpoint law are degenerate
--   - reading: E[endpoint proposals] of Q^{(j*)} → expectedProposals = ∑_j p_j·((E_{q_j} a_j)⁻¹ if j ≤ j* else 1); reason: rejection sampling with J fixed uses a geometric number of proposals with mean (E_{q_j} a_j)⁻¹; J > j* uses one proposal
--   - encoding: hafnian of W_b (row and column i repeated b_i times) → haf over fixed-point-free involutions of Σ i, Fin (b i), each edge counted once; reason: standard definition of the hafnian as a sum over perfect matchings
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, Eqs. (S58)–(S61), SM p. 9 (PDF 15), Sec. SIV E

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_ef.hex_4b.Def_LossyGBS_Setup
import Definitions.hex_ce.hex_e1.Def_LossyGBS_Sampler
import Definitions.hex_31.hex_d6.Def_LossyGBS_Reset
import Definitions.hex_28.hex_9d.Def_LossyGBS_Pair
open scoped ENNReal Matrix
open MeasureTheory Filter Topology Asymptotics
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace LossyGBS

/-- **Eqs. (S60)–(S61)** with **(S58)**, **(S59)** (exact sampling of the first `j*` pair sectors;
arXiv:2610.06526v1, SM p. 9, PDF 15).  Let `M = N ≥ 1`, `U` unitary, `W = UUᵀ`, `r > 0`,
`0 ≤ η ≤ 1`, `α = N/2`, `j* ∈ ℕ`.
1. (S58) the independent-pair endpoint law is `q_j(b) = j!/α^j · haf(|W_b|^{∘2})/b!` for `|b| = 2j`;
2. `|haf W_b|² ≤ M_j haf(|W_b|^{∘2})`, `M_j = (2j − 1)!!`;
3. (S59) `R_j = (E_{q_j} a_j)⁻¹ = M_j α^j/(α)_j ≤ M_j`;
4. (S60) `TV(P, Q^{(j*)}) ≤ 1 − (1 − q)^α ∑_{j=0}^{j*} (α)_j q^j/j!`;
5. (S61) `E[endpoint proposals] = 1 + ∑_{j=2}^{j*} p_j (R_j − 1)`. -/
theorem eq_S60_S61 (N : ℕ) (hN : 0 < N) (U : Matrix (Fin N) (Fin N) ℂ) (hU : IsIsometry U)
    (r : ℝ) (hr : 0 < r) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (jstar : ℕ) :
    (∀ j : ℕ, ∀ b ∈ sectorSupport N j, indepSector U j b =
      (j.factorial : ℝ) / ((N : ℝ) / 2) ^ j * haf (repMat (absSq (pairW U)) b) / multiFact b) ∧
    (∀ j : ℕ, ∀ b ∈ sectorSupport N j,
      ‖haf (repMat (pairW U) b)‖ ^ 2 ≤ numMatchings j * haf (repMat (absSq (pairW U)) b)) ∧
    (∀ j : ℕ, proposalMean U j = numMatchings j * ((N : ℝ) / 2) ^ j / rising ((N : ℝ) / 2) j ∧
      proposalMean U j ≤ numMatchings j) ∧
    tvDist (targetLaw r η U) (pairExactLaw jstar U r η) ≤
      ENNReal.ofReal (1 - (1 - pairQ r η) ^ ((N : ℝ) / 2) *
        ∑ j ∈ Finset.range (jstar + 1),
          rising ((N : ℝ) / 2) j * pairQ r η ^ j / (j.factorial : ℝ)) ∧
    expectedProposals jstar U r η =
      1 + ∑ j ∈ Finset.Icc 2 jstar, pairNB N r η j * (proposalMean U j - 1) := by sorry

end LossyGBS
