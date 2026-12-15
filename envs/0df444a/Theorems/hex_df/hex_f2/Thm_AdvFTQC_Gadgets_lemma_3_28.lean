-- Prove2me | Theorems.hex_df.hex_f2.Thm_AdvFTQC_Gadgets_lemma_3_28
-- name    : AdvFTQC.Gadgets.lemma_3_28
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T06:40:40.6816+00:00
-- url     : https://prove2.me/theorems/dff20ee3-c946-5953-97f9-45a7c023e544
-- title:
--   Lemma 3.28 — Pauli input deviations and Pauli faults suffice to verify (mending) fault tolerance
-- statement:
--   Let $\mathcal Q$ be a quantum circuit, $D_{\rm in}$, $D_{\rm out}$ decorated codes with CSS encoding maps, $\mathcal E_{\rm run}$ bad sets and $\bar{\mathcal O}$ a set of superoperators (all as in Definition 3.27).
--   1. If for every $\ell\in\mathbb N$, every operator $\rho$ on $k_{\rm in}+\ell$ qudits, every **Pauli** $\mathcal E_{\rm in}\sqcup[\ell]$-deviation $\sigma$ of $\mathrm{Enc}_{\rm in}\otimes I_\ell(\rho\otimes\Gamma_{\rm in})$, every $\mathcal E_{\rm run}$-avoiding **Pauli** fault $\mathcal F$ and every postselection $\zeta$, $\mathcal Q[\mathcal F,\zeta]\otimes I_\ell(\sigma)$ is an $\mathcal E_{\rm out}\sqcup[\ell]$-deviation of $(\mathrm{Enc}_{\rm out}\circ\bar{\mathcal O})\otimes I_\ell(\rho\otimes\Gamma_{\rm out})$, then $(\mathcal Q,\mathcal E_{\rm run},D_{\rm in},D_{\rm out})$ is a fault-tolerant gadget for $\bar{\mathcal O}$.
--   2. The (fault-tolerant) gadget is mending if for every $\ell$, $\rho$, every Pauli $[\ell]$-deviation $\sigma$ of $\mathrm{Enc}_{\rm in}\otimes I_\ell(\rho\otimes\Gamma_{\rm in})$, every $\mathcal E_{\rm run}$-avoiding Pauli fault $\mathcal F$ and every $\zeta$, $\mathcal Q[\mathcal F,\zeta]\otimes I_\ell(\sigma)=\sum_{i=1}^m\sigma_i$ with each $\sigma_i$ an $\mathcal E_{\rm out}\sqcup[\ell]$-deviation of $(\mathrm{Enc}_{\rm out}\circ\bar{\mathcal O}\circ L_i)\otimes I_\ell(\rho\otimes\Gamma_{\rm out})$ for some superoperator $L_i$.
--
--   A Pauli fault is $\mathcal E_{\rm run}$-avoiding when its support is (Definition 3.21).
--
--   Differences from the source:
--   - generalization: a postselection ζ ∈ C^M (M = ⊔_i F_q^{m_i}) turns Q into Q[ζ] by replacing the i-th CF* gate by its ζ_i-postselected version (Def. 3.18) → a circuit stores each time step as an arbitrary function of ζ ∈ C^M, M any finite type (Q[ζ]_t = step t ζ); reason: every circuit of Def. 3.18 is an instance (its steps depend on ζ through the CF* gates), so the statement specializes to the source; the argument uses only linearity in the faults and the splitting of ζ by gadget
--   - encoding: N_in ≅ [n_in], N_out ≅ [n_out] (associated isomorphisms); codes on [n]; F_q^{k+k'}; external system of ℓ qudits → embeddings I ↪ N, O ↪ N with the codes on I and O; logical and gauge registers finite types K, K' (K ⊕ K'); external system Fin ℓ; reason: relabelling of qudit sets; same instances
--   - encoding: Enc : F_q^{k+k'} → (C_Z + C_X^⊥)/(C_Z ∩ C_X^⊥); |S⟩ = (1/|S|) Σ_{x∈S} |x⟩ (p. 19) → Enc stored as a linear lift enc with Enc(x) = enc x + (C_Z ∩ C_X^⊥); |S⟩ = |S|^{-1/2} Σ_{x∈S} |x⟩; reason: a linear lift always exists and everything depends on it only through the coset; the isometry of p. 22 needs |S|^{-1/2}, and since deviations are defined up to proportionality and linear combinations the normalisation changes no instance
--   - encoding: Init_Z(ρ) = |0⟩⟨0|, Init_X(ρ) = |+⟩⟨+|; ρ' an arbitrary density operator on N ∖ N_in → the linear maps ρ ↦ tr(ρ)|0⟩⟨0|, ρ ↦ tr(ρ)|+⟩⟨+|; ρ' = |0⟩⟨0|; reason: superoperators are linear and the two agree on density operators; Q(ρ) does not depend on ρ' (Def. 3.18)
--   - reading: Def. 3.27: Q is a quantum circuit (Q_1 applies Init_X or Init_Z to every qudit of N ∖ N_in) and D_in, D_out are decorated codes with CSS encoding maps → IsFTGadget includes Q.IsWellFormed (T ≥ 1 and Q[ζ]_1 = Q' ⊗ ⊗_{v∉N_in} Init_{α_v} for every ζ) and the validity of Enc_in, Enc_out; reason: the standing assumptions of Defs. 3.18 and 3.27 are part of the notion; Q_1 is named, so T ≥ 1
--   - reading: E ⊔ [ℓ]-deviation; [ℓ]-deviation (Def. 3.27) → extBad E (Fin ℓ): the bad sets E on the code block and none on the external system; an [ℓ]-deviation has no bad sets; reason: [ℓ] is the unprotected external system (footnote 12), so it contributes no bad sets
--   - reading: Def. 3.27 (mending): 'then Q[F, ζ] ⊗ I_ℓ(σ) … is of the form Q[F] ⊗ I_ℓ(σ) = Σ σ_i' → Q[F, ζ] ⊗ I_ℓ(σ) = Σ σ_i; reason: the sentence first introduces Q[F, ζ] ⊗ I_ℓ(σ), and Lemmas 3.28 and 3.30 write Q[F, ζ]; Q[F] is the same expression with ζ dropped
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 3.28, p. 29

import Mathlib
import Definitions.hex_ad.hex_b8.Def_AdvFTQC_Gadgets_FaultTolerance

open scoped BigOperators Matrix

namespace AdvFTQC.Gadgets

/-- **Lemma 3.28** (Breuckmann–Golowich–Vazirani, arXiv:2608.16857v2, p. 29). Let `Q` be a quantum
circuit and `D_in`, `D_out` decorated codes with CSS encoding maps. (1) If for every `ℓ`, every `ρ`,
every *Pauli* `E_in ⊔ [ℓ]`-deviation `σ` of `Enc_in ⊗ I_ℓ(ρ ⊗ Γ_in)` and every `E_run`-avoiding
*Pauli* fault `F` and postselection `ζ`, `Q[F, ζ] ⊗ I_ℓ(σ)` is an `E_out ⊔ [ℓ]`-deviation of
`(Enc_out ∘ Ō) ⊗ I_ℓ(ρ ⊗ Γ_out)`, then `(Q, E_run, D_in, D_out)` is a fault-tolerant gadget for `Ō`.
(2) The gadget is mending if for every `ℓ`, `ρ`, every Pauli `[ℓ]`-deviation `σ` of
`Enc_in ⊗ I_ℓ(ρ ⊗ Γ_in)`, and every `E_run`-avoiding Pauli fault `F` and postselection `ζ`,
`Q[F, ζ] ⊗ I_ℓ(σ) = Σ_i σ_i` with each `σ_i` an `E_out ⊔ [ℓ]`-deviation of
`(Enc_out ∘ Ō ∘ L_i) ⊗ I_ℓ(ρ ⊗ Γ_out)` for some superoperator `L_i`. -/
theorem lemma_3_28 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {N I O M : Type} {T : ℕ} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O]
    {Kin K'in Kout K'out : Type} [Fintype Kin] [DecidableEq Kin] [Fintype K'in]
    [DecidableEq K'in] [Fintype Kout] [DecidableEq Kout] [Fintype K'out] [DecidableEq K'out]
    (Q : Circuit F N I O M T) (Erun : Set (Finset (N × Fin T)))
    (Din : DecoratedCode F I Kin K'in) (Dout : DecoratedCode F O Kout K'out)
    (Ob : Set (SupOp F Kin Kout))
    (hQ : Q.IsWellFormed) (hDin : Din.IsValid) (hDout : Dout.IsValid) :
    ((∀ (ℓ : ℕ) (ρ : Op F (Kin ⊕ Fin ℓ)) (σ : Op F (I ⊕ Fin ℓ)),
        IsPauliDev (extBad Din.E (Fin ℓ)) (Din.encSet (Fin ℓ) {ρ}) σ →
        ∀ Fa : Fin T → SupOp F N N, IsPauliFault Fa → IsAvoiding Erun (faultSupp Fa) →
        ∀ ζ : M → ℂ,
          IsDev (extBad Dout.E (Fin ℓ)) (Dout.encSet (Fin ℓ) (logicalImage Ob (Fin ℓ) ρ))
            (Q.corruptedRun Fa ζ (Fin ℓ) σ)) →
      IsFTGadget Q Erun Din Dout Ob) ∧
    (IsFTGadget Q Erun Din Dout Ob →
      (∀ (ℓ : ℕ) (ρ : Op F (Kin ⊕ Fin ℓ)) (σ : Op F (I ⊕ Fin ℓ)),
        IsPauliDev (extBad (∅ : Set (Finset I)) (Fin ℓ)) (Din.encSet (Fin ℓ) {ρ}) σ →
        ∀ Fa : Fin T → SupOp F N N, IsPauliFault Fa → IsAvoiding Erun (faultSupp Fa) →
        ∀ ζ : M → ℂ,
          ∃ (r : ℕ) (σs : Fin r → Op F (O ⊕ Fin ℓ)) (Ls : Fin r → SupOp F Kin Kin),
            Q.corruptedRun Fa ζ (Fin ℓ) σ = ∑ j, σs j ∧
            ∀ j, IsDev (extBad Dout.E (Fin ℓ))
              (Dout.encSet (Fin ℓ) (logicalImage (compRight Ob (Ls j)) (Fin ℓ) ρ)) (σs j)) →
      IsMending Q Erun Din Dout Ob) := by sorry

end AdvFTQC.Gadgets
