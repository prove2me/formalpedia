-- Prove2me | Theorems.hex_e4.hex_11.Thm_MixedTomoReduction_proposition_5_3
-- name    : MixedTomoReduction.proposition_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:16.589374+00:00
-- url     : https://prove2.me/theorems/e4110964-ff63-57c0-807a-924d8ee319ab
-- title:
--   Computing the moments of $\hat\sigma_v$ with the moment operator
-- statement:
--   Let $n,d,k\ge1$ and let $\psi_{\mathrm{sym}}$ be a mixed state on $\vee^n\mathbb C^d$. If $|v\rangle$ is the outcome of Hayashi's measurement on $\psi_{\mathrm{sym}}$ and $\hat\sigma_v=\frac{d+n}{n}|v\rangle\langle v|-\frac1nI_d$, then
--   $$\mathbf E\,\hat\sigma_v^{\otimes k}=\operatorname{tr}_{1\dots n}\big(M^{(k)}_{\mathrm{mom}}\cdot\psi_{\mathrm{sym}}\otimes I_d^{\otimes k}\big).$$
--
--   The moments of the Grier–Pashayan–Schaeffer estimator thereby reduce to the operators $M^{(1)}_{\mathrm{mom}},M^{(2)}_{\mathrm{mom}}$ of Lemmas 5.5 and 5.6.
--
--   Differences from the source:
--   - encoding: ψ_sym a mixed state on ∨ⁿℂᵈ → a density matrix ψ on (ℂᵈ)^{⊗n} with Π_sym ψ = ψ; reason: a PSD operator has range in ∨ⁿℂᵈ iff Π_sym ψ = ψ
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 31, Proposition 5.3

import Mathlib
import Definitions.hex_d2.hex_e1.Def_MixedTomoReduction_Estimators

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Proposition 5.3 (p. 31): `E σ̂_v^{⊗k} = tr_{1…n}(M^{(k)}_mom · ψ_sym ⊗ I_d^{⊗k})`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem proposition_5_3 (d n k : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (ψ : Op (Word (Fin d) n)) (hψ : IsSymState n ψ) :
    hayashiMean n ψ (fun v => tensorPower k (gpsEst n v)) =
      traceFirst n k (momentOp n k * tensorAppend ψ (1 : Op (Word (Fin d) k))) := by sorry

end MixedTomoReduction
