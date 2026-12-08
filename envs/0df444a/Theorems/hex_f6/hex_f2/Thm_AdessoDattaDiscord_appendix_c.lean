-- Prove2me | Theorems.hex_f6.hex_f2.Thm_AdessoDattaDiscord_appendix_c
-- name    : AdessoDattaDiscord.appendix_c
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:44:29.143484+00:00
-- url     : https://prove2.me/theorems/f6f2c9f0-589f-5988-ab42-005e055b6f9d
-- title:
--   Appendix C example (pp. 5-6): spectrum $\{1,1,n\}$ and $\mathcal E_G(\sigma_{AST})=f[t+s(1-t)]$ (corrected: $a$ read as $s$)
-- statement:
--   Let $s,n\ge1$, $0\le t\le1$, and $\sigma_{ABST}=\mathcal B_{AS}(t)(\sigma^{in}_{AB}\oplus\sigma^{in}_{ST})\mathcal B_{AS}(t)$, where $\sigma^{in}_{AB}$ and $\sigma^{in}_{ST}$ are two-mode squeezed vacua (standard form $a=b=n$, $c=-d=\sqrt{n^2-1}$, resp. $a=b=s$, $c=-d=\sqrt{s^2-1}$) and $\mathcal B_{AS}(t)$ is the beam splitter on modes $A,S$ in the standard form of Eq. (2) with $a=-b=\sqrt t$, $c=d=\sqrt{1-t}$. Then:
--
--   1. $\sigma_{AST}$ has symplectic spectrum $\{1,1,n\}$;
--   2. $\mathcal E_G(\sigma_{AST})=f[t+s(1-t)]$;
--   3. this equals the conditional entropy of $A$ after heterodyne detection of $B$: $\det\varepsilon(\sigma_{AB},\mathbb 1)=(t+s(1-t))^2$, and heterodyne is optimal, $E^{\min}(\sigma_{AB})=(t+s(1-t))^2$.
--
--   Differences from the source:
--   - reading: Gaussian EoF ℰ_G: convex roof of the entropy of entanglement over decompositions into pure Gaussian states (p. 3) → gaussianEoF σ = inf {f(√det α') | σ' pure CM, σ − σ' ⪰ 0}, α' the block of mode A; reason: the paper's own CM formula ℰ_G(σ_AB) = inf_{σ'_AB ≤ σ_AB, det σ'_AB = 1} f(√det α') on p. 3; pure = all symplectic eigenvalues 1 (for two modes ⇔ det σ' = 1 for a physical σ')
--   - encoding: symplectic eigenvalues ν_i of an n-mode CM (moduli of the eigenvalues of iΩσ) → HasSymplecticSpectrum σ ν: Williamson form σ = S(⊕ⱼ νⱼ𝟙₂)Sᵀ with S Ω Sᵀ = Ω; IsPure σ: physical with all νⱼ = 1; spectra compared as multisets; reason: Williamson's theorem: for a positive-definite CM the two descriptions give the same multiset; same instances
--   - encoding: modes A, B, S, T and reductions Tr_X (σ_AST, σ_AB, σ_B) → four-mode CMs on Fin 4 × Fin 2 with (A, B, S, T) = (0, 1, 2, 3); reductions are principal submatrices (marginal τ modesAST, marginal τ modesAB, block τ 1 1); reason: the CM of a reduced Gaussian state is the principal submatrix of its modes; same instances
--   - correction: Eq. (4): first branch [2C² + (−1+B)(−A+D) + 2|C|√(…)]/(−1+B)², which reads 0/0 at B = 1 → Emin A B C D := A when B = 1, Eq. (4) as printed for B ≠ 1; reason: boundary convention; evidence: for a physical CM, B = 1 forces γ = 0 (β is then a pure one-mode CM and σ ≥ 0 with σ+iΩ ≥ 0 decouples), so C = 0, D = A and ε = α for every seed, det ε = A; the first-branch condition holds as 0 ≤ 0. Excluded cases: none
--   - correction: ℰ_G(σ_AST) = f[t + a(1 − t)] → ℰ_G(σ_AST) = f[t + s(1 − t)]; reason: notation: 'a' is not defined in Appendix C; the squeezing of σ^in_ST is a = b ≡ s (p. 5); numerically √E^min(σ_AB) = √det ε(σ_AB, 𝟙) = t + s(1 − t) at (s, n, t) = (10, 1000, 0.5), (3, 3, 0.3), (2, 5, 0.8), (5, 2, 0.1), (1.5, 1.5, 0.6), (4, 1, 0.5), (1, 4, 0.5); excluded cases: none
-- source:
--   G. Adesso, A. Datta, Quantum versus classical correlations in Gaussian states, arXiv:1003.4979v2, Appendix C example (pp. 5-6), p. 6

import Mathlib
import Definitions.hex_c3.hex_24.Def_AdessoDattaDiscord_CovarianceMatrix
import Definitions.hex_55.hex_d2.Def_AdessoDattaDiscord_GaussianDiscord
import Definitions.hex_46.hex_75.Def_AdessoDattaDiscord_Emin
import Definitions.hex_f5.hex_79.Def_AdessoDattaDiscord_GaussianEoF
import Definitions.hex_01.hex_68.Def_AdessoDattaDiscord_Families

open Matrix

namespace AdessoDattaDiscord

/-- Appendix C example (arXiv:1003.4979v2, pp. 5-6; corrected: `a` read as `s`). For
`σ_ABST = B_AS(t)(σ^in_AB ⊕ σ^in_ST)B_AS(t)` with two-mode squeezed vacua `σ^in_AB` (parameter `n`)
and `σ^in_ST` (parameter `s`) and the beam splitter of transmittivity `t`: (i) `σ_AST` has
symplectic spectrum `{1, 1, n}`; (ii) `ℰ_G(σ_AST) = f[t + s(1 − t)]`; (iii) this is the conditional
entropy of `A` after heterodyne detection of `B` (`det ε(σ_AB, 𝟙) = (t + s(1 − t))²`), which is
optimal (`= E^min(σ_AB)`). -/
theorem appendix_c (s n t : ℝ) (hs : 1 ≤ s) (hn : 1 ≤ n) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∃ ν : Fin 3 → ℝ, HasSymplecticSpectrum (marginal (appCState s n t) modesAST) ν ∧
      Finset.univ.val.map ν = {1, 1, n}) ∧
    gaussianEoF (marginal (appCState s n t) modesAST) = entropyF (t + s * (1 - t)) ∧
    (condCM (marginal (appCState s n t) modesAB) 1).det = (t + s * (1 - t)) ^ 2 ∧
    EminCM (marginal (appCState s n t) modesAB) = (t + s * (1 - t)) ^ 2 := by sorry

end AdessoDattaDiscord
