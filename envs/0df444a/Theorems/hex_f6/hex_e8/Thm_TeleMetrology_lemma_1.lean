-- Prove2me | Theorems.hex_f6.hex_e8.Thm_TeleMetrology_lemma_1
-- name    : TeleMetrology.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:59.074927+00:00
-- url     : https://prove2.me/theorems/f6e8c58a-7a28-5e47-ace0-3dc486224941
-- title:
--   Lemma 1 (stretching of adaptive metrology), Eq. (6) (corrected: jointly teleportation-covariant family)
-- statement:
--   **(i) Finite dimension.** Let $(\mathcal E_t)_{t\in T}$ be channels $\mathbb C^d\to\mathbb C^{d'}$ that are jointly teleportation-covariant (one correction unitary $V$ for each Weyl operator, the same for every $t$). For every $n$ and every valid adaptive protocol $P$ with $n$ probings there is a CPTP map $\bar\Lambda$ from $(\mathbb C^d\otimes\mathbb C^{d'})^{\otimes n}$ to the output system, independent of $t$, such that for every $t$
--   $$\rho^n_{ab}(t)=\bar\Lambda\big(\rho_{\mathcal E_t}^{\otimes n}\big).$$
--   **(ii) Bosonic.** Let $(\mathcal E_t)_{t\in T}$ be channels from $m$ to $m'$ modes that are jointly displacement-covariant. For every $n$ and every valid adaptive protocol $P$ that is energy-bounded for the family there are channels $\bar\Lambda_\mu$ ($\mu\in\mathbb R$), independent of $t$, such that for every $t$
--   $$\big\|\rho^n_{ab}(t)-\bar\Lambda_\mu\big(\rho^{\mu\,\otimes n}_{\mathcal E_t}\big)\big\|_1\to0\qquad(\mu\to\infty).$$
--
--   Differences from the source:
--   - correction: E_θ teleportation-covariant: for each teleportation unitary U some unitary V with E_θ(UρU†) = V E_θ(ρ) V† (Eq. (2), p. 2), V allowed to depend on θ → jointly teleportation-covariant: for each U one V for every parameter value (IsJointlyTeleCovariant; IsJointlyDispCovariant for bosonic channels); reason: evidence: Lemma 1's Λ̄ is θ-independent (PDF 2), built from the teleportation LOCC with Bob's corrections V_k (Fig. 2-3 captions, PDF 3, 7), which is θ-independent only if V_k is; footnote [62] excludes loss parameters, whose corrections depend on η. Counterexample to the printed statement: E_θ(ρ) = e^{-iθZ/2} ρ e^{iθZ/2} is covariant at each θ with B(ρ_{E_θ}) = 1, but n sequential uses on |+⟩ give QFI n² > n for n ≥ 2. Excluded cases: families whose correction unitaries depend on the parameter (e.g. unitary or loss-parameter families); every family the paper treats satisfies the premise
--   - generalization: a family E_θ indexed by the real parameter θ (or the pair k ∈ {0, 1}) → a family E_t indexed by an arbitrary type T; reason: specializes to T = Θ ⊆ ℝ and to T = {0, 1}
--   - reading: ρ^n_ab(θ) = lim_µ Λ̄_µ(ρ^{µ⊗n}_{E_θ}) for bosonic channels (Eq. (6); trace-norm limit, Eq. (33)) → ∃ channels Λ̄_µ (µ ∈ ℝ, Kraus operators) independent of t with ‖ρ^n_ab(t) − Λ̄_µ(ρ^{µ⊗n}_{E_t})‖₁ → 0 as µ → ∞, for every energy-bounded protocol; reason: the proof's Eqs. (32)-(33) state the trace-norm limit for protocols with energy bound N(n) (PDF 8-9)
--   - generalization: bosonic adaptive protocols with registers bounded in energy by N(n) for any θ and µ (PDF 8) → BProtocol with registers made of a finite-dimensional system and finitely many modes, channels given by Kraus operators; EnergyBounded bounds, for each parameter value t, the mean photon number of every state fed into a probing by a finite N(t); reason: the paper's class is contained in this one (a uniform bound is a bound at each t; the paper bounds all register states, the Lean only those fed into probings); the proof, Eqs. (27)-(33), uses the bound only at the parameter value it treats, so the trace-norm limit holds for the larger class
-- source:
--   S. Pirandola and C. Lupo, Ultimate Precision of Adaptive Noise Estimation, arXiv:1609.02160v3, Lemma 1, p. 2

import Mathlib
import Definitions.hex_98.hex_ba.Def_TeleMetrology_Finite
import Definitions.hex_a3.hex_2a.Def_TeleMetrology_Bosonic

open Filter Topology
open scoped ENNReal

namespace TeleMetrology

/-- **Lemma 1 (stretching of adaptive metrology)**, Eq. (6), p. 2 (arXiv:1609.02160v3), with
the joint teleportation-covariance correction (one correction unitary for every parameter value).

(i) *Finite dimension.* For a family `E t` (`t ∈ T`) of jointly teleportation-covariant channels
`ℂ^d → ℂ^{d'}` and every valid adaptive protocol `P` with `n` probings there is one CPTP map
`Λ̄`, independent of `t`, with `ρ^n_ab(t) = Λ̄(ρ_{E_t}^{⊗n})` for every `t`.

(ii) *Bosonic.* For a family of jointly displacement-covariant channels from `m` to `m'` modes
and every valid protocol that is energy-bounded for the family, there are channels `Λ̄_µ`,
independent of `t`, with `‖ρ^n_ab(t) − Λ̄_µ(ρ^{µ ⊗ n}_{E_t})‖₁ → 0` as `µ → ∞`, for every `t`. -/
theorem lemma_1 :
    (∀ (d d' n : ℕ) (T : Type) (E : T → Chan (Fin d) (Fin d')),
      (∀ t, IsCPTP (E t)) → IsJointlyTeleCovariant E →
      ∀ P : Protocol d d' n, P.IsValid →
        ∃ Λ : Chan (Fin n → Fin d × Fin d') P.Out, IsCPTP Λ ∧
          ∀ t, P.output (E t) = Λ (tensorPow (choi (E t)) n)) ∧
    (∀ (m m' n : ℕ) (T : Type) (E : T → ℕ → Matrix (Fock m') (Fock m) ℂ),
      (∀ t, IsKraus (E t)) → IsJointlyDispCovariant E →
      ∀ P : BProtocol m m' n, P.IsValid → P.EnergyBounded E →
        ∃ Λ : ℝ → ℕ → Matrix (Reg P.kOut P.MOut) (Fin n → Fock m × Fock m') ℂ,
          (∀ mu, IsKraus (Λ mu)) ∧
          ∀ t, Tendsto
            (fun mu => opTraceNorm (P.output (E t) - krausApply (Λ mu) (tensorPow (choiMu mu (E t)) n)))
            atTop (𝓝 0)) := by sorry

end TeleMetrology
