-- Prove2me | Theorems.hex_df.hex_42.Thm_TakeokaWildeNoise_eq_38_48
-- name    : TakeokaWildeNoise.eq_38_48
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:48.85374+00:00
-- url     : https://prove2.me/theorems/df42c415-fdb4-5d61-bce7-709a4302c568
-- title:
--   Eqs. (38)-(48) — covariance matrix of the probe output and the symplectic transformation $S$ (corrected: single-copy probe state)
-- statement:
--   Use the quadrature order $(\hat x_B,\hat x_R,\hat p_B,\hat p_R)$, vacuum covariance matrix $I/2$, and $\Omega=\begin{pmatrix}0&I_2\\-I_2&0\end{pmatrix}$.
--
--   1. For $\eta\in[0,1]$ and $N_B,N_S\ge0$, the covariance matrix of $\sigma_{N_B}=(\mathrm{id}_R\otimes\mathcal L_{\eta,N_B})(|\psi_{\rm TMS}(N_S)\rangle\langle\psi_{\rm TMS}(N_S)|)$ is $V$ of (38)-(41).
--   2. $S$ of (42)-(44) is symplectic, $S\Omega S^T=\Omega$; it does not depend on $N_B$.
--   3. $S$ diagonalizes $V$ when $N_B=0$: $SVS^T$ is diagonal.
--   4. For $\eta\in[0,1)$ and $N_B\ge0$, $SVS^T$ has the form (45),
--   $$\begin{pmatrix}a_s&-c_s&0&0\\-c_s&b_s&0&0\\0&0&a_s&c_s\\0&0&c_s&b_s\end{pmatrix}.$$
--   As $N_S\to\infty$, $a_s=N_B+\frac12+O(1/N_S)$, $b_s=(1-\eta)N_S+\eta N_B+\frac12+O(1/N_S)$ and $c_s=\sqrt\eta N_B+O(1/N_S)$ (Eqs. (46)-(48)).
--
--   Differences from the source:
--   - correction: σ_{N^i_B} ≡ [(id_R ⊗ L_{η,N^i_B})(|ψ_TMS(N_S)⟩⟨ψ_TMS(N_S)|)]^{⊗M} (26) in (27)-(37) → the single-copy state σ_{N^i_B} = (id_R ⊗ L_{η,N^i_B})(|ψ_TMS(N_S)⟩⟨ψ_TMS(N_S)|) (M = 1); reason: notation repair: with the M-fold power the left sides of (27)-(37) would be M·D, M·V, F^M and M·I_F, while the right sides are single-copy thermal-state quantities; (33) writes M·D(σ_{N^1_B}‖σ_{N^2_B}) with the same σ, and (37) is said to agree with the single-copy value [53, Eq. (63)]; counterexample to the literal reading: M = 2, η = 0 gives D(σ‖σ′) = 2D(θ(N¹)‖θ(N²)) ≠ D(θ(N¹)‖θ(N²)) for N¹ ≠ N² with N² > 0
--   - encoding: single bosonic modes with annihilation operators â, ê and the unitaries defined by the Heisenberg relations (3)-(4) and (6)-(7) → Fock space ℓ²(ℕ), two modes ℓ²(ℕ × ℕ), no photon-number cutoff; the beam splitter and two-mode squeezer as Fock matrices U|j,k⟩ = Â^jÊ^kU|0,0⟩/√(j!k!) with Â = Uâ†U†, Ê = Uê†U† obtained by inverting (3)-(4), (6)-(7), and U|0,0⟩ the vacuum (beam splitter) or ∑ₙ G^{−1/2}((G−1)/G)^{n/2}|n,n⟩ (squeezer); channels by (2) with a coordinate partial trace; reason: the unitary is determined by the Heisenberg relations up to a global phase, which does not change the channel; checked numerically against the covariance matrix (38)-(41)
--   - encoding: expansions for large N_S, O(1/N_S), lim_{N_S→∞} → Filter.atTop on N_S ∈ ℝ; O(1/N_S) as Asymptotics.IsBigO atTop (fun N_S => 1/N_S), constants depending on the fixed η (or G), N^1_B, N^2_B; limits as Tendsto with the limit value stated; reason: the paper's asymptotic statements for fixed parameters
--   - reading: quadrature order of (38) not stated → R̂ = (x̂_B, x̂_R, p̂_B, p̂_R), x̂ = (â+â†)/√2, p̂ = (â−â†)/(i√2), vacuum CM I/2; reason: a = ηN_S + (1−η)N_B + 1/2 in the (1,1) entry is the variance of the channel output B, and b = N_S + 1/2 that of R; with this order S is symplectic for Ω = [[0, I], [−I, 0]] and the pattern (45) holds (checked numerically)
--   - generalization: the setting η ∈ [0, 1) of the thermal-channel section → items 1-3 for η ∈ [0, 1]; reason: (38)-(44) are also valid at η = 1; the asymptotic item 4 keeps η ∈ [0, 1)
--   - encoding: a_s, b_s, c_s of (45) → the entries (SVSᵀ)₀₀, (SVSᵀ)₁₁ and −(SVSᵀ)₀₁, with the pattern (45) stated as an equality of matrices; reason: the same quantities
--   - encoding: covariance matrix of σ_{N_B} → covMat: ½⟨{R̂ᵢ, R̂ⱼ}⟩ − ⟨R̂ᵢ⟩⟨R̂ⱼ⟩ with Re Tr[ρ·] computed from Fock coefficient series; reason: the standard covariance matrix with vacuum I/2 (the convention of (38)-(41))
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, Eqs. (38)-(48), p. 6

import Mathlib
import Definitions.hex_36.hex_4d.Def_TakeokaWildeNoise_Bosonic
import Definitions.hex_85.hex_1a.Def_TakeokaWildeNoise_Covariance

open scoped Topology
open Filter Asymptotics

namespace TakeokaWildeNoise

/-- Eqs. (38)-(48) (arXiv:1611.09165v1, p. 6), quadrature order `(x̂_B, x̂_R, p̂_B, p̂_R)`, vacuum
covariance matrix `I/2`, `Ω = [[0, I₂], [−I₂, 0]]`:

1. for `η ∈ [0, 1]`, `N_B, N_S ≥ 0`, the covariance matrix of the single-copy output
   `σ_{N_B} = (id_R ⊗ L_{η,N_B})(|ψ_TMS(N_S)⟩⟨ψ_TMS(N_S)|)` is `V` of (38)-(41);
2. `S` of (42)-(44) is symplectic, `SΩSᵀ = Ω` (it does not depend on `N_B`);
3. `S` diagonalizes `V` when `N_B = 0`;
4. for `η ∈ [0, 1)`, `N_B ≥ 0`: `SVSᵀ` has the form (45), `[[a_s, −c_s, 0, 0], [−c_s, b_s, 0, 0],
   [0, 0, a_s, c_s], [0, 0, c_s, b_s]]`, and as `N_S → ∞`, `a_s = N_B + 1/2 + O(1/N_S)` (46),
   `b_s = (1−η)N_S + ηN_B + 1/2 + O(1/N_S)` (47), `c_s = √η N_B + O(1/N_S)` (48). -/
theorem eq_38_48 :
    (∀ η NB NS : ℝ, 0 ≤ η → η ≤ 1 → 0 ≤ NB → 0 ≤ NS →
      covMat (sigmaOut η NB NS) = cmV η NB NS) ∧
    (∀ η NS : ℝ, 0 ≤ η → η ≤ 1 → 0 ≤ NS →
      sympS η NS * omega4 * (sympS η NS).transpose = omega4) ∧
    (∀ η NS : ℝ, 0 ≤ η → η ≤ 1 → 0 ≤ NS →
      (sympS η NS * cmV η 0 NS * (sympS η NS).transpose).IsDiag) ∧
    (∀ η NB : ℝ, 0 ≤ η → η < 1 → 0 ≤ NB →
      (∀ NS : ℝ, 0 ≤ NS →
        sympS η NS * cmV η NB NS * (sympS η NS).transpose =
          let T := sympS η NS * cmV η NB NS * (sympS η NS).transpose
          !![T 0 0, T 0 1, 0, 0; T 0 1, T 1 1, 0, 0; 0, 0, T 0 0, -T 0 1; 0, 0, -T 0 1, T 1 1]) ∧
      (fun NS => (sympS η NS * cmV η NB NS * (sympS η NS).transpose) 0 0 - (NB + 1 / 2))
        =O[atTop] (fun NS => 1 / NS) ∧
      (fun NS => (sympS η NS * cmV η NB NS * (sympS η NS).transpose) 1 1 -
          ((1 - η) * NS + η * NB + 1 / 2)) =O[atTop] (fun NS => 1 / NS) ∧
      (fun NS => -(sympS η NS * cmV η NB NS * (sympS η NS).transpose) 0 1 - Real.sqrt η * NB)
        =O[atTop] (fun NS => 1 / NS)) := by sorry

end TakeokaWildeNoise
