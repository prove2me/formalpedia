-- Prove2me | Theorems.hex_ed.hex_2a.Thm_FTQLPhases_theorem_4
-- name    : FTQLPhases.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:13.366414+00:00
-- url     : https://prove2.me/theorems/ed2aca1d-36d2-5afc-b8b6-a08711e3612e
-- title:
--   Theorem 4 — single-shot state preparation: $|\bar0\rangle\langle\bar0|^{\otimes k}\sim|0\rangle\langle0|^{\otimes n}$ and $|\bar+\rangle\langle\bar+|^{\otimes k}\sim|+\rangle\langle+|^{\otimes n}$
-- statement:
--   Let $V$ be a CSS code family ($d\ge2$) on a lattice family. (1) If the X-type generators with Z-type corrections support single-shot QEC according to Theorem 3 for Z-type Pauli channels with a finite-depth circuit $\Lambda^X_{EC}$ (and the X-type corrections of Z-syndromes are valid corrections), then $|\bar0\rangle\langle\bar0|^{\otimes k}$ and $|0\rangle\langle0|^{\otimes n}$ are in the same FTQL phase w.r.t. $(N^{\mathrm{exc}}_{\tau,\epsilon},M_\zeta)$. (2) Similarly, if V supports single-shot QEC for X-type Pauli channels with $\Lambda^Z_{EC}$, then $|\bar+\rangle\langle\bar+|^{\otimes k}$ and $|+\rangle\langle+|^{\otimes n}$ are in the same FTQL phase w.r.t. $(N^{\mathrm{exc}}_{\tau,\epsilon},M_\zeta)$. Here $\epsilon=1/\Omega(\mathrm{poly}(n))$ and $N^{\mathrm{exc}}$ is relative to the full recovery $\Lambda^X_{EC}\circ\Lambda^Z_{EC}$.
--
--   Differences from the source:
--   - encoding: systems of growing size n; ≈ is ‖·‖₁ = 1/Ω(poly(n)) (Eq. (1)) → families indexed by k with n_k = |V_k| qudits; f(k) ≤ C (n_k + 1)^(−c) for constants C, c > 0 and all k; reason: for real-valued quantities a bound for all k with a larger C is the same as a bound for all large n
--   - reading: "for all ρ ∈ Σ, X(ρ) ≈ Y(ρ)" → one pair of decay constants for all ρ ∈ Σ(n) (the sup form of Definition 7); reason: with state-dependent constants the statement says nothing about the family of sets; Definition 7 writes the sup explicitly
--   - reading: gates may add unentangled qudits or trace out qudits (p. 3) → one register of qudit slots per system; added or traced-out qudits are idle slots in a fixed state, reset by local channels; noise acts on every slot; reason: keeps all maps on one Hilbert space per system; adding or discarding a qudit is a local reset channel on an idle slot
--   - reading: range-r gate: supported in a ball of radius ≤ r of a lattice in ℝ^D; z nearest neighbours, balls of ≤ γ(rt)^D sites → region of diameter ≤ r in the site graph (extended graph distance); lattice family with ≤ z neighbours per site and ≤ γR^D sites per ball of radius R ≥ 1; reason: Appendix D (Eq. (D6)) lets one layer spread a support by r; graph and Euclidean distances on a regular lattice agree up to constants absorbed in γ
--   - reading: QL circuit Λ = K^(b) ∘ C^(b) ∘ … ∘ K^(1) ∘ C^(1) (Eq. (6)); deterministic w.r.t. Σ and a subsystem A (Eq. (5)) → blocks K^(a) ∘ C^(a) whose last K may be absent; an empty C^(a) carries its one noise layer N_1 (Eq. (19) with ℓ = 0); the identity has no blocks; the subsystem A of Eq. (5) is existentially chosen; reason: Eq. (6) does not say how an LC circuit is a QL circuit; Eq. (19) at ℓ = 0 and p. 9 (identity) fix the noise locations
--   - reading: Definition 8: for all τ < τ⋆, ζ < ζ⋆; η continuous with η(0,0) = 0 → τ ∈ (0, τ⋆), ζ ∈ [0, ζ⋆); η continuous on [0, τ⋆) × [0, ζ⋆) with η(0,0) = 0 and η ≥ 0 there; one recovery channel R₂ per (τ, ζ); reason: noise classes are indexed by τ ∈ (0,1) (Definition 5) and η(τ, ζ) is a noise strength (strengths lie in [0, 1), p. 6); ζ = 0 is noiseless measurement; R₂ precedes "for all N" as in property 2
--   - reading: "supports single-shot QEC according to Theorem 3, for Z-type Pauli channels with QEC circuit Λ^X_EC" → the X-type generators, Z-type corrections R^Z, Γ_X and μ̂_X satisfy IsSingleShot for Z-type errors, Λ^X_EC is a finite-depth circuit implementing (F10), and the X-type corrections R^X of Z-syndromes are valid corrections (symmetrically for (2)); reason: Appendix F 3-4: the pair (S^X_0, Λ^X_EC) satisfies the properties for Z-type errors; R^X is needed to define N^exc relative to Λ^X_EC ∘ Λ^Z_EC (p. 43)
--   - reading: the states |0̄⟩⟨0̄|^{⊗k}, |0⟩⟨0|^{⊗n} are in the same FTQL phase → single-state sets (Section III D) with the trace decoding map into a one-dimensional logical space; |0̄⟩^{⊗k} ∝ Π^X_0 |0⟩^{⊗n}, |+̄⟩^{⊗k} ∝ Π^Z_0 |+⟩^{⊗n} (Eq. (F41)); reason: for a single state Ω has one element; Eq. (F41) fixes the logical states
--   - encoding: ϵ = 1/Ω(poly(n)) → a function ϵ(k) with ϵ(k) ≤ C(n_k + 1)^(−c); reason: as in Theorem 3
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Theorem 4, p. 19 (proof in Appendix F 4)

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_4e.hex_74.Def_FTQLPhases_Lattice
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
import Definitions.hex_21.hex_28.Def_FTQLPhases_Circuits
import Definitions.hex_ff.hex_02.Def_FTQLPhases_Phases
import Definitions.hex_da.hex_39.Def_FTQLPhases_Stabilizer
import Definitions.hex_c2.hex_cb.Def_FTQLPhases_SingleShot

/-!
Coane, Gu, Kubica, arXiv:2609.39879v1, Theorem 4, p. 19 (proof in Appendix F 4).
CSS code with X-type generators `a_i` and Z-type generators `b_j`. "Supports single-shot QEC
according to Theorem 3 for Z-type Pauli channels with `Λ^X_EC`": the measured X-type generators,
Z-type corrections `R^Z`, excitation graph `Γ_X` and `μ̂_X` satisfy the properties of Section VI B
and Appendix F 1 for Z-type errors, and `Λ^X_EC` is a finite-depth circuit implementing (F10); the
X-type corrections `R^X` of Z-syndromes are valid corrections. Symmetrically for the second
conjunct. `N^exc_{τ,ϵ}` is relative to the full recovery `Λ^X_EC ∘ Λ^Z_EC` (corrections
`R^X_{σ_Z} R^Z_{σ_X}`, all generators), as in Appendix F 4; `ϵ = 1/Ω(poly(n))`. The states are
single states (Section III D) with the one-dimensional decoding map `Tr`; `|0̄⟩⟨0̄|^{⊗k}` and
`|+̄⟩⟨+̄|^{⊗k}` are the logical states of Eq. (F41).
-/

open Matrix

namespace FTQLPhases

/-- **Theorem 4.** Single-shot state preparation: `|0̄⟩⟨0̄|^{⊗k} ∼ |0⟩⟨0|^{⊗n}` (and
`|+̄⟩⟨+̄|^{⊗k} ∼ |+⟩⟨+|^{⊗n}`) w.r.t. `(N^exc_{τ,ϵ}, M_ζ)`. -/
theorem theorem_4 {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (G : ∀ k, SimpleGraph (V k)) (D z : ℕ) (γ : ℝ) (hlat : IsLatticeFamily G D z γ)
    (mx mz : ℕ → ℕ) (ax : ∀ k, Fin (mx k) → V k → ZMod d) (bz : ∀ k, Fin (mz k) → V k → ZMod d)
    (corrZ : ∀ k, Syn (mx k) d → PauliVec (V k) d) (corrX : ∀ k, Syn (mz k) d → PauliVec (V k) d)
    (ΓX : ∀ k, SimpleGraph (Fin (mx k))) (ΓZ : ∀ k, SimpleGraph (Fin (mz k)))
    (mhatX : ∀ k, Syn (mx k) d → Syn (mx k) d) (mhatZ : ∀ k, Syn (mz k) d → Syn (mz k) d)
    (KX KZ : ∀ k, MFCircuit (V k) d) (ϵ : ℕ → ℝ) (hϵ : PolySmall (famSize V) ϵ) :
    let Cd : ∀ k, StabCode (V k) d := fun k => cssCode (ax k) (bz k)
    let SX : ∀ k, SSData (V k) d (Cd k) :=
      fun k => ⟨mx k, Fin.castAdd (mz k), corrZ k, ΓX k, mhatX k⟩
    let SZ : ∀ k, SSData (V k) d (Cd k) :=
      fun k => ⟨mz k, Fin.natAdd (mx k), corrX k, ΓZ k, mhatZ k⟩
    let NE : ℝ → ∀ k, Set (SupOp (Cfg (V k) d) (Cfg (V k) d)) :=
      fun τ k => (Cd k).NExc id (cssCorr (corrZ k) (corrX k)) τ (ϵ k)
    ((IsSingleShot G Cd SX (fun _ w => IsZType w) ∧ (∀ k, IsECCircuit (G k) (SX k) (KX k)) ∧
        (∃ r : ℕ → ℕ, (∀ k, (KX k).IsRange (G k) (r k)) ∧
          UnifBounded (fun k => ((r k * (QLCircuit.ofMF (KX k)).depth : ℕ) : ℝ))) ∧
        (∀ k σ, (Cd k).IsValidSyn (SZ k).sel σ →
          (Cd k).synd (SZ k).sel (corrX k σ) = -σ ∧ corrX k (-σ) = -corrX k σ ∧
            IsXType (corrX k σ))) →
      FTQLEquiv G (singletonFam (fun k => logicalZero (ax k) (bz k)))
        (singletonFam (fun _ => zeroState)) traceDecoder traceDecoder NE) ∧
    ((IsSingleShot G Cd SZ (fun _ w => IsXType w) ∧ (∀ k, IsECCircuit (G k) (SZ k) (KZ k)) ∧
        (∃ r : ℕ → ℕ, (∀ k, (KZ k).IsRange (G k) (r k)) ∧
          UnifBounded (fun k => ((r k * (QLCircuit.ofMF (KZ k)).depth : ℕ) : ℝ))) ∧
        (∀ k σ, (Cd k).IsValidSyn (SX k).sel σ →
          (Cd k).synd (SX k).sel (corrZ k σ) = -σ ∧ corrZ k (-σ) = -corrZ k σ ∧
            IsZType (corrZ k σ))) →
      FTQLEquiv G (singletonFam (fun k => logicalPlus (ax k) (bz k)))
        (singletonFam (fun _ => plusState)) traceDecoder traceDecoder NE) := by sorry

end FTQLPhases
