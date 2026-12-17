-- Prove2me | Theorems.hex_ff.hex_cb.Thm_PerfCompQPS_fixedci_instance
-- name    : PerfCompQPS.fixedci_instance
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:30:30.158663+00:00
-- url     : https://prove2.me/theorems/ffcbc07d-19db-5ffa-aaf6-67713cd1aaf7
-- title:
--   Q_qq is a FixedCI[1, s⋆] instance: yes → N_qq(ρ) = σ_qq for some ρ; no → F²(N_qq(ρ), σ_qq) ≤ s⋆ for every ρ
-- statement:
--   Let $\mathsf M'$ be any finite register, $\mathsf W$ a register of $w$ qubits and $0\preceq E\preceq I$ on $(\mathsf M',\mathsf W)$.
--   - (Yes) If some state $\tau$ on $(\mathsf M',\mathsf W)$ with $\operatorname{Tr}_{\mathsf M'}\tau=I_{\mathsf W}/2^w$ (a state a prover can produce on the retained EPR halves) has $\operatorname{Tr}(E\tau)\ge2/3$, then some state $\rho$ on $\mathsf X$ has $N_{qq}(\rho)=\sigma_{qq}$, hence $F^2(N_{qq}(\rho),\sigma_{qq})\ge1$.
--   - (No) If every state $\tau$ on $(\mathsf M',\mathsf W)$ with $\operatorname{Tr}_{\mathsf M'}\tau=I_{\mathsf W}/2^w$ has $\operatorname{Tr}(E\tau)\le1/3$, then every state $\rho$ on $\mathsf X$ has $F^2(N_{qq}(\rho),\sigma_{qq})\le s_\star$.
--
--   Differences from the source:
--   - reading: x ∈ I_yes / x ∈ I_no for the original qq-QAM system → some / every state τ on (M′, W) with W-marginal I_W/2^w has Tr(Eτ) ≥ 2/3 / ≤ 1/3; reason: these are exactly the states provers can produce (unitary equivalence of purifications, Lemma 2.1, as the proof uses on p. 18)
--   - generalization: E the acceptance effect of the qq-QAM verifier → E any operator with 0 ⪯ E ⪯ I on (M′, W), M′ any finite register; reason: the proof uses only 0 ⪯ E ⪯ I
--   - encoding: the circuit Q_qq is a FixedCI[1, s⋆] instance (yes: max_ρ F² ≥ 1, no: max_ρ F² ≤ s⋆) → the yes and no conditions for the channel N_qq that Q_qq induces; reason: the paper's argument is about the channel; N_qq(ρ) = σ_qq is the paper's yes conclusion
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, FixedCI[1, s⋆] instance Qqq (Section 4.1, PDF 17), p. 17

import Definitions.hex_71.hex_6a.Def_PerfCompQPS_FixedCI
import Definitions.hex_df.hex_92.Def_PerfCompQPS_Constants

open Matrix

namespace PerfCompQPS

open NovyPQZK.Main (fidelity IsDensity)
open scoped ComplexOrder

/-- Section 4.1 (pp. 17-18): `Q_qq` is an instance of `FixedCI[1, s⋆]`. Yes: if a state `τ` on `(M', W)`
reachable by a prover (its `W`-marginal is `I_W/2^w`) is accepted with probability `Tr(Eτ) ≥ 2/3`,
some state `ρ` on `X` has `N_qq(ρ) = σ_qq`, so `F²(N_qq(ρ), σ_qq) ≥ 1`. No: if every such `τ` has
`Tr(Eτ) ≤ 1/3`, then every state `ρ` on `X` has `F²(N_qq(ρ), σ_qq) ≤ s⋆`. -/
theorem fixedci_instance {μ : Type} [Fintype μ] [DecidableEq μ] (w : ℕ)
    (E : Matrix (μ × (Fin w → Bool)) (μ × (Fin w → Bool)) ℂ)
    (hE0 : E.PosSemidef) (hE1 : (1 - E).PosSemidef) :
    ((∃ τ : Matrix (μ × (Fin w → Bool)) (μ × (Fin w → Bool)) ℂ, IsDensity τ ∧
        WildeQIT.partialTraceLeft τ = ((2 : ℂ) ^ w)⁻¹ • (1 : Matrix _ _ ℂ) ∧
        2 / 3 ≤ (E * τ).trace.re) →
      ∃ ρ : Matrix ((Bool × μ) × (Fin w → Bool)) ((Bool × μ) × (Fin w → Bool)) ℂ,
        IsDensity ρ ∧ nqq E ρ = sigmaQQ w ∧ 1 ≤ fidelity (nqq E ρ) (sigmaQQ w) ^ 2) ∧
    ((∀ τ : Matrix (μ × (Fin w → Bool)) (μ × (Fin w → Bool)) ℂ, IsDensity τ →
        WildeQIT.partialTraceLeft τ = ((2 : ℂ) ^ w)⁻¹ • (1 : Matrix _ _ ℂ) →
        (E * τ).trace.re ≤ 1 / 3) →
      ∀ ρ : Matrix ((Bool × μ) × (Fin w → Bool)) ((Bool × μ) × (Fin w → Bool)) ℂ,
        IsDensity ρ → fidelity (nqq E ρ) (sigmaQQ w) ^ 2 ≤ sStar) := by sorry

end PerfCompQPS
