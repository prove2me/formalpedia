-- Prove2me | Theorems.hex_f3.hex_0b.Thm_FTQLPhases_theorem_1
-- name    : FTQLPhases.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:55.853758+00:00
-- url     : https://prove2.me/theorems/f30b74bf-473f-55d6-94c3-e5e07abbcd7e
-- title:
--   Theorem 1 — finite-depth locally reversible LC equivalence of stable sets implies FTQL equivalence (corrected: reversal circuit locally reversible on $\Sigma_2$)
-- statement:
--   Consider a system on a $D$-dimensional lattice family and two convex sets $\Sigma_i$ with decoding maps $D_i$, $D_1[\Sigma_1]=D_2[\Sigma_2]=\Omega$, both stable. Suppose $\Lambda:\Sigma_1\to\Sigma_2$ is an $(r_1,\ell)$ locally reversible LC circuit and its reversal circuit $\tilde\Lambda:\Sigma_2\to\Sigma_1$ is an $(r_2,\ell)$ LC circuit, itself locally reversible w.r.t. $\Sigma_2$ (with some reversal circuit of range $r'$, $r'\ell=O(r_2\ell)$), where $r=\max(r_1,r_2)$, $r\ell=O(1)$, and $\Lambda,\tilde\Lambda$ reverse each other w.r.t. $\Omega$ (Eq. (12)). Then $\Sigma_1\sim\Sigma_2$ (Definition 9) with respect to $(L_\tau,M_\zeta)$, $D_1$ and $D_2$.
--
--   Differences from the source:
--   - encoding: systems of growing size n; ≈ is ‖·‖₁ = 1/Ω(poly(n)) (Eq. (1)) → families indexed by k with n_k = |V_k| qudits; f(k) ≤ C (n_k + 1)^(−c) for constants C, c > 0 and all k; reason: for real-valued quantities a bound for all k with a larger C is the same as a bound for all large n
--   - reading: "for all ρ ∈ Σ, X(ρ) ≈ Y(ρ)" → one pair of decay constants for all ρ ∈ Σ(n) (the sup form of Definition 7); reason: with state-dependent constants the statement says nothing about the family of sets; Definition 7 writes the sup explicitly
--   - reading: gates may add unentangled qudits or trace out qudits (p. 3) → one register of qudit slots per system; added or traced-out qudits are idle slots in a fixed state, reset by local channels; noise acts on every slot; reason: keeps all maps on one Hilbert space per system; adding or discarding a qudit is a local reset channel on an idle slot
--   - reading: range-r gate: supported in a ball of radius ≤ r of a lattice in ℝ^D; z nearest neighbours, balls of ≤ γ(rt)^D sites → region of diameter ≤ r in the site graph (extended graph distance); lattice family with ≤ z neighbours per site and ≤ γR^D sites per ball of radius R ≥ 1; reason: Appendix D (Eq. (D6)) lets one layer spread a support by r; graph and Euclidean distances on a regular lattice agree up to constants absorbed in γ
--   - reading: QL circuit Λ = K^(b) ∘ C^(b) ∘ … ∘ K^(1) ∘ C^(1) (Eq. (6)); deterministic w.r.t. Σ and a subsystem A (Eq. (5)) → blocks K^(a) ∘ C^(a) whose last K may be absent; an empty C^(a) carries its one noise layer N_1 (Eq. (19) with ℓ = 0); the identity has no blocks; the subsystem A of Eq. (5) is existentially chosen; reason: Eq. (6) does not say how an LC circuit is a QL circuit; Eq. (19) at ℓ = 0 and p. 9 (identity) fix the noise locations
--   - reading: Definition 8: for all τ < τ⋆, ζ < ζ⋆; η continuous with η(0,0) = 0 → τ ∈ (0, τ⋆), ζ ∈ [0, ζ⋆); η continuous on [0, τ⋆) × [0, ζ⋆) with η(0,0) = 0 and η ≥ 0 there; one recovery channel R₂ per (τ, ζ); reason: noise classes are indexed by τ ∈ (0,1) (Definition 5) and η(τ, ζ) is a noise strength (strengths lie in [0, 1), p. 6); ζ = 0 is noiseless measurement; R₂ precedes "for all N" as in property 2
--   - reading: the gate C̃_{i,α} of the reversal "corresponding" to C_{i,α} → C̃_{i,α} and C_{i,α} act within a common region of range r = max(r₁, r₂); reason: the reversal gate undoes C_{i,α} at its location; this is what bounds the dressed channel (Eq. (41))
--   - correction: "its reversal circuit Λ̃ : Σ₂ → Σ₁ is an (r₂, ℓ) LC circuit" → Λ̃ is in addition locally reversible w.r.t. Σ₂ (Eq. (2)) with some reversal circuit of range r′, r′ℓ = O(r₂ℓ); reason: the proof (p. 13) applies Lemma 5 to Λ̃, which needs Λ̃ locally reversible, and Definition 9 needs both circuits to be QL circuits, built from locally reversible LC circuits; excluded: reversal circuits that are not locally reversible on Σ₂ (the paper gives no argument that Λ̃ is; Λ need not map Σ₁ onto Σ₂); no counterexample to the printed statement is known
--   - encoding: rℓ = O(1) → sup_k max(r₁, r₂)·ℓ < ∞; reason: O(1) uniform over the family
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Theorem 1, p. 13 (proof on p. 13)

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_4e.hex_74.Def_FTQLPhases_Lattice
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
import Definitions.hex_21.hex_28.Def_FTQLPhases_Circuits
import Definitions.hex_ff.hex_02.Def_FTQLPhases_Phases

/-!
Coane, Gu, Kubica, arXiv:2609.39879v1, Theorem 1, p. 13.
Families over `k` (`n = |V k|`), lattice family with constants `D, z, γ`; `Σ_i` convex sets of
states, `D_i` decoding channels with `D₁[Σ₁] = D₂[Σ₂]`; both stable (Definition 10);
`Λ : Σ₁ → Σ₂` an `(r₁, ℓ)` locally reversible LC circuit with reversal `Λ̃ : Σ₂ → Σ₁` an
`(r₂, ℓ)` LC circuit, `rℓ = O(1)`, Eq. (12). Conclusion: `Σ₁ ∼ Σ₂` w.r.t. `(L_τ, M_ζ)`, `D₁`, `D₂`.
Correction (added assumption, disclosed): `Λ̃` is also locally reversible w.r.t. `Σ₂` (Eq. (2)),
with some reversal circuit of range `r'`, `r'ℓ = O(r₂ℓ)` (`IsLocRev`); the proof applies Lemma 5
to `Λ̃`, and Definition 9 needs both circuits to be QL circuits, i.e. built from locally reversible
LC circuits.
-/

open Matrix

namespace FTQLPhases

/-- **Theorem 1.** Two stable convex sets with the same encoded information connected by
finite-depth locally reversible LC circuits are in the same FTQL phase w.r.t. local stochastic
noise. -/
theorem theorem_1 {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {d : ℕ} [NeZero d] {Lg : Type} [Fintype Lg] [DecidableEq Lg]
    (G : ∀ k, SimpleGraph (V k)) (D z : ℕ) (γ : ℝ) (hlat : IsLatticeFamily G D z γ)
    (S₁ S₂ : ∀ k, Set (Op (V k) d)) (hS₁ : IsConvexStates S₁) (hS₂ : IsConvexStates S₂)
    (ℓ r₁ r₂ : ℕ → ℕ) (Λ : ∀ k, LCCircuit (V k) d (ℓ k))
    (rg : ∀ k i, Fin ((Λ k).m i) → SupOp (Cfg (V k) d) (Cfg (V k) d))
    (rr : ∀ k i, Fin ((Λ k).m i) → Finset (V k))
    (hΛ : ∀ k, (Λ k).IsRange (G k) (r₁ k))
    (hΛt : ∀ k, ((Λ k).reversal (rg k) (rr k)).IsRange (G k) (r₂ k))
    (hrev : IsLocRevWith G ℓ Λ rg rr (fun k => max (r₁ k) (r₂ k)) S₁)
    (hmap₁ : MapsTo (fun k => (Λ k).apply) S₁ S₂)
    (hmap₂ : MapsTo (fun k => ((Λ k).reversal (rg k) (rr k)).apply) S₂ S₁)
    (hrev' : IsLocRev G ℓ (fun k => (Λ k).reversal (rg k) (rr k)) r₂ S₂)
    (hfin : UnifBounded (fun k => ((max (r₁ k) (r₂ k) * ℓ k : ℕ) : ℝ)))
    (D₁ D₂ : ∀ k, SupOp (Cfg (V k) d) Lg) (hD₁ : IsDecoding D₁) (hD₂ : IsDecoding D₂)
    (hΩ : ∀ k, D₁ k '' S₁ k = D₂ k '' S₂ k) (hst₁ : IsStable S₁ D₁) (hst₂ : IsStable S₂ D₂)
    (h12 : ReverseEachOther (fun k => (Λ k).apply)
      (fun k => ((Λ k).reversal (rg k) (rr k)).apply) S₁ S₂ D₁ D₂) :
    FTQLEquiv G S₁ S₂ D₁ D₂ (fun τ k => LocStoch (V := V k) (d := d) τ) := by sorry

end FTQLPhases
