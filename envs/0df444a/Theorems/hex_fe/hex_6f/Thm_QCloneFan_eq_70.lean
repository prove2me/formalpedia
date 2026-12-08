-- Prove2me | Theorems.hex_fe.hex_6f.Thm_QCloneFan_eq_70
-- name    : QCloneFan.eq_70
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:03:14.392485+00:00
-- url     : https://prove2.me/theorems/fe6fa382-3dcf-5d83-9bb1-4690b0cf0f78
-- title:
--   Eqs. (69)-(70) — the unified construction (s_M ⊗ I)|n⟩|Φ⁺⟩^{⊗(M−N)} and its trace over the ancillas
-- statement:
--   With the unnormalized `|Φ⁺⟩ = Σ_i |ii⟩` and `M = N + k`: (70) for every occupation vector `n` with `|n| = N`, `(s_M ⊗ I^{⊗(M−N)})(|n⟩ ⊗ |Φ⁺⟩^{⊗(M−N)}) = C(M,N)^{-1/2} Σ_κ √(∏_j (n_j+κ_j)!/(n_j! κ_j!)) |n+κ⟩|κ⟩` (sum over `|κ| = M − N`; `C(M,N)^{-1/2}` is the overall factor the text omits), which is the Fan et al. map (64) up to that factor; and (69) traced over the ancillas equals Werner's output (57) up to normalization: `Tr_anc |v⟩⟨v| = (d[M]/d[N]) ρ_out` for `|v⟩ = (s_M ⊗ I^{⊗(M−N)})(|ψ⟩^{⊗N} ⊗ |Φ⁺⟩^{⊗(M−N)})`. Registers: the `M` qudits (the `N` inputs, then the first halves of the `|Φ⁺⟩`) and the `M − N` ancilla qudits (the second halves).
--
--   Differences from the source:
--   - reading: "up to an unimportant overall normalization factor" → unnormalized |Φ⁺⟩ = Σ_i|ii⟩ and the explicit factor C(M,N)^{-1/2} in (70); (69) traced over the ancillas = (d[M]/d[N]) × (57); reason: the text fixes no normalization; with these conventions both identities are exact
--   - encoding: registers of (69) → the M qudits (inputs, then first halves of the |Φ⁺⟩) and the M − N ancilla qudits; reason: as in (69)
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. III.B, Eqs. (69)-(70), p. 21

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. III.B, Eqs. (69)-(70)** (arXiv:1301.2956v4, p. 21; Wang et al.). With the unnormalized
`|Φ⁺⟩ = Σ_i |ii⟩` and `M = N + k`:
(70) for every occupation vector `n` with `|n| = N`,
`(s_M ⊗ I^{⊗(M−N)})(|n⟩ ⊗ |Φ⁺⟩^{⊗(M−N)}) = C(M,N)^{-1/2} Σ_κ √(∏_j (n_j+κ_j)!/(n_j! κ_j!)) |n+κ⟩|κ⟩`
(sum over `|κ| = M − N`; `C(M,N)^{-1/2}` is the overall factor the text omits), which is the Fan
et al. map (64) up to that factor; and (69) traced over the ancillas equals Werner's output (57)
up to normalization: `Tr_anc |v⟩⟨v| = (d[M]/d[N]) ρ_out` for
`|v⟩ = (s_M ⊗ I^{⊗(M−N)})(|ψ⟩^{⊗N} ⊗ |Φ⁺⟩^{⊗(M−N)})`.
Registers: the `M` qudits (the `N` inputs, then the first halves of the `|Φ⁺⟩`) and the `M − N`
ancilla qudits (the second halves). -/
theorem eq_70 (d N k : ℕ) (hd : 2 ≤ d) :
    (∀ n ∈ Finset.Nat.antidiagonalTuple d N,
      let inp : (Fin (N + k) → Fin d) → (Fin k → Fin d) → ℂ := fun w v =>
        symState N n (fun t => w (Fin.castAdd k t)) *
          (if (fun t => w (Fin.natAdd N t)) = v then 1 else 0)
      (fun p : (Fin (N + k) → Fin d) × (Fin k → Fin d) =>
          ∑ w', MixedCloning.Optimal.symProjector (Fin d) (N + k) p.1 w' * inp w' p.2) =
        fun p => (((Real.sqrt (Nat.choose (N + k) N))⁻¹ : ℝ) : ℂ) *
          ∑ κ ∈ Finset.Nat.antidiagonalTuple d k,
            (Real.sqrt (∏ t, (((n t + κ t).factorial : ℕ) : ℝ) /
              (((n t).factorial * (κ t).factorial : ℕ) : ℝ)) : ℂ) *
            symState (N + k) (n + κ) p.1 * symState k κ p.2) ∧
    (∀ ψ : Fin d → ℂ, IsUnitVec ψ →
      let inp : (Fin (N + k) → Fin d) → (Fin k → Fin d) → ℂ := fun w v =>
        (∏ t : Fin N, ψ (w (Fin.castAdd k t))) *
          (if (fun t => w (Fin.natAdd N t)) = v then 1 else 0)
      let v : (Fin (N + k) → Fin d) × (Fin k → Fin d) → ℂ := fun p =>
        ∑ w', MixedCloning.Optimal.symProjector (Fin d) (N + k) p.1 w' * inp w' p.2
      QAlgorithms.traceRight (ketbra v v) =
        ((MixedCloning.Optimal.symDimension d (N + k) : ℂ) / MixedCloning.Optimal.symDimension d N) •
          wernerOut d N k ψ) := by sorry

end QCloneFan
