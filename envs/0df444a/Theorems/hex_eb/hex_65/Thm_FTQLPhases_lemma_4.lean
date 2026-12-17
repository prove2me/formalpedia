-- Prove2me | Theorems.hex_eb.hex_65.Thm_FTQLPhases_lemma_4
-- name    : FTQLPhases.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:49.303629+00:00
-- url     : https://prove2.me/theorems/eb6506ea-5054-5120-960c-268a82b16e07
-- title:
--   Lemma 4 — an FTQL trivial convex set whose decoder distinguishes two states is not stable
-- statement:
--   Let $\Sigma$ be FTQL trivial (Definition 11) with decoding map $D$, and let $\rho_1,\rho_2\in\Sigma$ with $D(\rho_1)\not\approx D(\rho_2)$. Then $\Sigma$ is not stable: no recovery channel $R$ and $\lambda^\star>0$ make $L_{\lambda^\star}$ $R$-recoverable.
--
--   Differences from the source:
--   - encoding: systems of growing size n; ≈ is ‖·‖₁ = 1/Ω(poly(n)) (Eq. (1)) → families indexed by k with n_k = |V_k| qudits; f(k) ≤ C (n_k + 1)^(−c) for constants C, c > 0 and all k; reason: for real-valued quantities a bound for all k with a larger C is the same as a bound for all large n
--   - reading: "for all ρ ∈ Σ, X(ρ) ≈ Y(ρ)" → one pair of decay constants for all ρ ∈ Σ(n) (the sup form of Definition 7); reason: with state-dependent constants the statement says nothing about the family of sets; Definition 7 writes the sup explicitly
--   - reading: D(ρ₁) ≉ D(ρ₂) for two states ρ₁, ρ₂ ∈ Σ → families ρ₁(k), ρ₂(k) ∈ Σ(k) with ‖D(ρ₁) − D(ρ₂)‖₁ not 1/Ω(poly(n)); reason: ≉ is the negation of ≈ for families (the proof: "decays slower than 1/O(poly(n))")
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Lemma 4, p. 11

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
import Definitions.hex_ff.hex_02.Def_FTQLPhases_Phases

/-!
Coane, Gu, Kubica, arXiv:2609.39879v1, Lemma 4, p. 11.
`ρ₁, ρ₂` are families of states of `Σ` with `D(ρ₁) ≉ D(ρ₂)` (the trace distance is not
`1/Ω(poly(n))`). "Not stable": no recovery channel and `λ⋆ > 0` make `L_{λ⋆}` recoverable.
-/

open Matrix

namespace FTQLPhases

/-- **Lemma 4.** An FTQL trivial convex set whose decoding map distinguishes two of its states is
not stable. -/
theorem lemma_4 {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {d : ℕ} [NeZero d] {Lg : Type} [Fintype Lg] [DecidableEq Lg]
    (S : ∀ k, Set (Op (V k) d)) (hS : IsConvexStates S) (htriv : IsFTQLTrivial S)
    (D : ∀ k, SupOp (Cfg (V k) d) Lg) (hD : IsDecoding D) (ρ₁ ρ₂ : ∀ k, Op (V k) d)
    (h₁ : ∀ k, ρ₁ k ∈ S k) (h₂ : ∀ k, ρ₂ k ∈ S k)
    (hdist : ¬ PolySmall (famSize V) (fun k => trDist (D k (ρ₁ k)) (D k (ρ₂ k)))) :
    ¬ IsStable S D := by sorry

end FTQLPhases
