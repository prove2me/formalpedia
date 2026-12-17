-- Prove2me | Theorems.hex_ee.hex_20.Thm_KDistinctLB_claim_4_6
-- name    : KDistinctLB.claim_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:17.051234+00:00
-- url     : https://prove2.me/theorems/ee207a9c-3209-5353-9153-6c191b1ac865
-- title:
--   Claim 4.6 — $\Upsilon^{\triangle}_\mu\sum_\sigma\alpha_\sigma|\hat\sigma\rangle=\sum_\tau(\sum_{\sigma\in S^{\triangle}[\mu,\tau]}\alpha_\sigma)|\mu,\hat\tau\rangle$
-- statement:
--   In the relaxed Equal Element Problem, for a type $\mu$ of positive probability and complex numbers $\alpha_\sigma$,
--   $$\Upsilon^\triangle_\mu\sum_{\sigma\in\mathbb Z_q^n}\alpha_\sigma|\hat\sigma\rangle=\sum_{\tau\in\mathbb Z_q^\mu}\Bigl(\sum_{\sigma\in S^\triangle[\mu,\tau]}\alpha_\sigma\Bigr)|\mu,\hat\tau\rangle,$$
--   both for $\triangle$ empty ($\Upsilon_\mu$ and $S[\mu,\tau]$) and for the pseudo-knowledge operator of an arbitrary pseudo-knowledge system, in particular for $\triangle\in\{+,-,\partial i\}$.
--
--   Differences from the source:
--   - encoding: a partition of [n] into blocks (Definition 4.1) → an equivalence relation Setoid (Fin n); blocks are its classes, ℤ_q^μ is Quotient μ → ZMod q; reason: equivalence relations and partitions correspond bijectively
--   - generalization: the types M are partitions of [n] → the types M carry a map part : M → partitions; reason: an injective map is the paper's setting; the same statement covers highlighted partitions (Section 6), whose underlying partitions repeat
--   - encoding: operators on X, Y and their tensor products with A → matrices on ℂ^{ℤ_q^n}, ℂ^I and on product index types; Υ acts as Υ ⊗ I_A and U_t as I ⊗ U_t; reason: ℂ^ι ⊗ ℂ^κ = ℂ^{ι×κ}; the paper also omits the identities on extra registers (p. 12)
--   - generalization: △ ∈ {∅, +, −, ∂i} → △ empty, or any pseudo-knowledge system; reason: the computation does not use the form of L^△; +, −, ∂i are special cases
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 27, Claim 4.6

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions

open Classical

namespace KDistinctLB

/-- **Claim 4.6** (arXiv:2604.05133v2, p. 27). In the relaxed Equal Element Problem, for complex
numbers `α_σ`:
`Υ^△_μ (Σ_σ α_σ|σ̂⟩) = Σ_{τ∈ℤ_q^μ} (Σ_{σ∈S^△[μ,τ]} α_σ)|μ, τ̂⟩`, for `△` empty (`Υ_μ`, `S[μ,τ]`)
and for the pseudo-knowledge operator of any pseudo-knowledge system (in particular `+`, `−`,
`∂i`). -/
theorem claim_4_6 {n q : ℕ} [NeZero q] {M R : Type*} [Fintype M] [Fintype R]
    (part : M → Setoid (Fin n)) (pM : M → ℝ) (correct : M → R → Prop) (μ : M)
    (hμ : 0 < pM μ) (α : Inp n q → ℂ) (L : M → Set (Finset (Fin n))) :
    app ((relaxedProblem (q := q) part pM correct).UpsT μ) (∑ σ, α σ • fourier σ) =
        ∑ τ : Quotient (part μ) → ZMod q,
          (∑ σ ∈ Sset (part μ) τ, α σ) • relaxedFourier part μ τ ∧
      app ((relaxedProblem (q := q) part pM correct).knowOpT L μ) (∑ σ, α σ • fourier σ) =
        ∑ τ : Quotient (part μ) → ZMod q,
          (∑ σ ∈ SsetL (part μ) (L μ) τ, α σ) • relaxedFourier part μ τ := by sorry

end KDistinctLB
