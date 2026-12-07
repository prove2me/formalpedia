-- Prove2me | Theorems.hex_fc.hex_7f.Thm_AdessoEoF_eq_S75
-- name    : AdessoEoF.eq_S75
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:56.856517+00:00
-- url     : https://prove2.me/theorems/fc7f41c6-0a0d-5cda-b3e8-c2e691b4d83f
-- title:
--   Eq. (S75) — $E_F=g(\sinh^2r_0)$ for two-mode squeezed thermal states
-- statement:
--   Let $V=\begin{pmatrix}aI_2&kZ\\kZ&bI_2\end{pmatrix}$, $Z=\mathrm{diag}(1,-1)$, $k\ge0$, be a physical covariance matrix.
--
--   1. The Gaussian state with covariance $V$ is entangled iff $k^2>(a-\tfrac12)(b-\tfrac12)$.
--   2. If it is entangled, set $L=\sqrt{(a+b)^2-4k^2}$, $K=2(ab-k^2)+\tfrac12$, $\vartheta=\mathrm{artanh}\,\frac{2k}{a+b}$ and $r_0=\tfrac12[\vartheta-\mathrm{arcosh}(K/L)]$. Then $K/L\ge1$, $r_0$ is the smaller root of $(a+b)\cosh2r-2k\sinh2r=K$, and every Gaussian state $\rho$ with covariance $V$ has
--   $$
--   E_F(\rho)=g(\sinh^2r_0).
--   $$
--
--   Formulas derived earlier under the presumption of Gaussian optimality are exact.
--
--   Differences from the source:
--   - reading: $E_F$ as the infimum over pure-state decompositions $\rho=\sum_j p_j|\psi_j\rangle\langle\psi_j|$ (Eq. (1)); Sec. S2 also mentions decompositions by probability measures → infimum over countable decompositions (indexed by $\mathbb N$, components arbitrary unit vectors), valued in $[0,\infty]$; reason: Eq. (1) is the definition the paper states; finite ensembles are padded with zero weights
--   - encoding: a Gaussian state: Gaussian characteristic (Wigner) function with first moments $d$ and covariance $V$ → a density matrix with finite photon-number moments of all orders whose every quadrature $\ell^{\mathsf T}R$ has the moments of $N(\ell^{\mathsf T}d,\ell^{\mathsf T}V\ell)$; reason: a state is Gaussian iff all quadrature distributions are normal (restriction of the characteristic function to rays); normal laws are moment-determinate
--   - reading: an entangled (non-separable) two-mode Gaussian state / covariance matrix → $V$ is not $\ge\gamma_A\oplus\gamma_B$ for any physical single-mode covariance matrices (Werner–Wolf criterion); reason: the paper fixes no criterion; Werner–Wolf characterizes separability of Gaussian states
--   - encoding: $r_0$ is the smaller root → $r_0$ is a root and $r_0\le r$ for every real root $r$; reason: same content
--   - encoding: the state in standard form (up to local unitaries) → every Gaussian state with covariance $V$, any first moments; reason: local displacements do not change $E_F$; the standard form is the stated covariance matrix
--   - reading: $r_0=\tfrac12[\vartheta-\operatorname{arcosh}(K/L)]$, which presupposes $K/L\ge1$ → the conclusion also states $K/L\ge1$ for every entangled state of this form; reason: arcosh is defined only on $[1,\infty)$, so the page's formula asserts it implicitly; it is equivalent to the defining equation having a real root
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, p. 12, Eqs. (S74)-(S75)

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Definitions.hex_4b.hex_7a.Def_AdessoEoF_Gaussian

namespace AdessoEoF

/-- **Two-mode squeezed thermal states, Eqs. (S74)–(S75).** arXiv:2608.01909v3, p. 12. Let
`V = [[aI₂, k diag(1,−1)], [k diag(1,−1), bI₂]]` with `k ≥ 0` be a physical covariance matrix.
1. The Gaussian state with covariance `V` is entangled iff `k² > (a − 1/2)(b − 1/2)`.
2. If it is entangled, then with `L = √((a+b)² − 4k²)`, `K = 2(ab − k²) + 1/2`,
   `ϑ = artanh(2k/(a+b))` and `r₀ = [ϑ − arcosh(K/L)]/2`: `K/L ≥ 1`; `r₀` solves
   `(a+b) cosh 2r − 2k sinh 2r = K` and is the smallest real solution; and every Gaussian state
   `ρ` with covariance `V` (any first moments) has `E_F(ρ) = g(sinh² r₀)`. -/
theorem eq_S75 (a b k : ℝ) (hk : 0 ≤ k) (hV : IsPhysicalCM Ω2 (stCM a b k)) :
    (¬ IsSepCM2 (stCM a b k) ↔ (a - 1 / 2) * (b - 1 / 2) < k ^ 2) ∧
    (¬ IsSepCM2 (stCM a b k) →
      let L := Real.sqrt ((a + b) ^ 2 - 4 * k ^ 2)
      let K := 2 * (a * b - k ^ 2) + 1 / 2
      let ϑ := Real.artanh (2 * k / (a + b))
      let r₀ := (ϑ - Real.arcosh (K / L)) / 2
      1 ≤ K / L ∧
      (a + b) * Real.cosh (2 * r₀) - 2 * k * Real.sinh (2 * r₀) = K ∧
      (∀ r : ℝ, (a + b) * Real.cosh (2 * r) - 2 * k * Real.sinh (2 * r) = K → r₀ ≤ r) ∧
      ∀ (ρ : TwoModeIdx → TwoModeIdx → ℂ) (d : Fin 2 ⊕ Fin 2 → ℝ),
        IsGaussian2 ρ d (stCM a b k) → EF ρ = ENNReal.ofReal (gFun (Real.sinh r₀ ^ 2))) := by sorry

end AdessoEoF
