-- Prove2me | Theorems.hex_e3.hex_19.Thm_LossyGBS_eq_S42
-- name    : LossyGBS.eq_S42
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:03.116311+00:00
-- url     : https://prove2.me/theorems/e3198ba9-6f26-5c39-b190-27b4b794f7f4
-- title:
--   Eq. (S42) — the pair sampler reproduces the total photon number exactly
-- statement:
--   Let $M=N\ge1$, let $U\in\mathbb C^{N\times N}$ be unitary with $W=UU^T$, and let $r>0$. Put $\alpha=N/2$, $\tau=\eta m_0/(1+\eta n_0)$, $q=\tau^2$, $g=\eta n_0(1-\eta)/(1+\eta n_0)$ and $G=1+g$. Let $0\le\eta\le1$.
--
--   1. **Generating functions.** For real $|z|\le1$, the total-count generating functions of $Q_{\rm pair}$ and of the target $P=P_{\eta,U}$ are
--   $$\sum_mQ_{\rm pair}(m)z^{|m|}=(G-gz)^{-N}\Big[\frac{1-q}{1-q\{z/(G-gz)\}^2}\Big]^\alpha,$$
--   $$\sum_mP(m)z^{|m|}=\big[(1+\eta n_0(1-z))^2-\eta^2m_0^2(1-z)^2\big]^{-N/2},$$
--   and the two closed forms are equal.
--   2. **Total count.** Consequently, for every $k$, $\sum_{|m|=k}Q_{\rm pair}(m)=\sum_{|m|=k}P(m)$.
--   3. **Spatial law.** The target is the pure core followed by identical amplifiers, $P(m)=\sum_jp_j\sum_{|b|=2j}p_j(b)T_b(m)$, where $p_j(b)=\frac{j!}{(\alpha)_j}\frac{|\operatorname{haf}W_b|^2}{b!}$ are the exact sector laws. For $J=0,1$ the independent-pair endpoint law is exact: $q_0(b)=p_0(b)$ and $q_1(b)=p_1(b)$.
--
--   The total count is therefore exact, although the spatial distribution need not be.
--
--   Differences from the source:
--   - encoding: P_{η,V}: PNR law of N squeezed vacua and M − N vacua after uniform loss η and the interferometer V → countLaw (gaussState (I/2 + K₀)): the diagonal of the centered Gaussian density operator on ℓ²(ℕ^M) with covariance I/2 + K₀ (BosonicLearn.IsGaussianState, grouped quadratures, vacuum I/2), selected by choice; reason: Eq. (8): the lossy GBS state is exactly this Gaussian state, and a Gaussian state is determined by its characteristic function, so the choice is unique
--   - encoding: M = N inputs, α = N/2 (N not restricted) → 0 < N; reason: excludes only the empty system, where NB(0, ·) and the endpoint law are degenerate
--   - reading: same generating function for the total count; for J = 0, 1 the spatial law is also exact → HasSum of ∑ Q(m) z^{|m|} for real |z| ≤ 1 for both laws, equality of the closed forms, equality of the total-count laws, the amplifier representation P = ∑_j p_j ∑_b p_j(b) T_b (Sec. SIV A, Eq. (S58)), and q_j = p_j on |b| = 2j for j = 0, 1; reason: the amplifier representation is the sense of "exact spatial law" in Sec. SIV A–B
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, Eq. (S42), SM p. 7 (PDF 13), Sec. SIV A–B; Eqs. (S38)–(S41), (S58)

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

/-- **Eq. (S42)** (total photon number is exact; arXiv:2610.06526v1, SM p. 7, PDF 13).  Let `M = N ≥ 1`,
`U` unitary, `r > 0`, `0 ≤ η ≤ 1`, `α = N/2`, and `q, g, G` as in Eq. (S38).
1. For real `|z| ≤ 1` the total-count generating functions of `Q_pair` and of the target are
   `(G − gz)^{−N}[(1 − q)/(1 − q{z/(G − gz)}²)]^α` and
   `[(1 + ηn₀(1 − z))² − η²m₀²(1 − z)²]^{−N/2}`, and these are equal.
2. Hence the laws of the total count `∑ᵢ mᵢ` under `Q_pair` and under `P` coincide.
3. The target is the pure core followed by amplifiers: `P(m) = ∑_j p_j ∑_b p_j(b) T_b(m)` with the
   exact sector laws `p_j(b)` of Eq. (S58), and for `J = 0, 1` the independent-pair endpoint law is
   exact: `q_0(b) = p_0(b)`, `q_1(b) = p_1(b)` for `|b| = 0, 2`. -/
theorem eq_S42 (N : ℕ) (hN : 0 < N) (U : Matrix (Fin N) (Fin N) ℂ) (hU : IsIsometry U)
    (r : ℝ) (hr : 0 < r) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (∀ z : ℝ, |z| ≤ 1 →
      HasSum (fun m : Fin N → ℕ => pairLaw U r η m * z ^ (∑ i, m i))
          ((pairBigG r η - pairG r η * z) ^ (-(N : ℝ)) *
            ((1 - pairQ r η) / (1 - pairQ r η * (z / (pairBigG r η - pairG r η * z)) ^ 2)) ^
              ((N : ℝ) / 2)) ∧
      HasSum (fun m : Fin N → ℕ => targetLaw r η U m * z ^ (∑ i, m i))
          (((1 + η * n0 r * (1 - z)) ^ 2 - η ^ 2 * m0 r ^ 2 * (1 - z) ^ 2) ^ (-(N : ℝ) / 2)) ∧
      (pairBigG r η - pairG r η * z) ^ (-(N : ℝ)) *
          ((1 - pairQ r η) / (1 - pairQ r η * (z / (pairBigG r η - pairG r η * z)) ^ 2)) ^
            ((N : ℝ) / 2) =
        ((1 + η * n0 r * (1 - z)) ^ 2 - η ^ 2 * m0 r ^ 2 * (1 - z) ^ 2) ^ (-(N : ℝ) / 2)) ∧
    (∀ k : ℕ, totalCountLaw (pairLaw U r η) k = totalCountLaw (targetLaw r η U) k) ∧
    (∀ m : Fin N → ℕ, targetLaw r η U m = ∑' j : ℕ, pairNB N r η j *
      ∑ b ∈ sectorSupport N j, exactSector U j b * ampKernel (pairG r η) (pairBigG r η) b m) ∧
    (∀ b ∈ sectorSupport N 0, indepSector U 0 b = exactSector U 0 b) ∧
    (∀ b ∈ sectorSupport N 1, indepSector U 1 b = exactSector U 1 b) := by sorry

end LossyGBS
