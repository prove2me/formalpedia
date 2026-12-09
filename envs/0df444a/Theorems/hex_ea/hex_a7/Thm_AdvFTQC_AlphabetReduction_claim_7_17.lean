-- Prove2me | Theorems.hex_ea.hex_a7.Thm_AdvFTQC_AlphabetReduction_claim_7_17
-- name    : AdvFTQC.AlphabetReduction.claim_7_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T09:05:29.343636+00:00
-- url     : https://prove2.me/theorems/eaa71cd7-c0bd-5391-8c0f-a2e024a80c1e
-- title:
--   Claim 7.17 — the inductive invariant (81) after each window of $\tilde{\mathcal Q}$ (proof of Lemma 7.15; corrected: $2^{N'\times\{t',\dots,T''\}}$, $\lambda_{\rm out}$, middle gate of $\mathcal Q''$)
-- statement:
--   **Setting.** As in Claim 7.16: the circuits $\mathcal Q''$ and $\tilde{\mathcal Q}$, the input $\tilde\sigma=(\tilde P_0\circ\widetilde{\mathrm{Enc}}_{\rm in})\otimes I_\ell(\tilde\rho)$ (78), the $\tilde{\mathcal E}_{\rm run}$-avoiding Pauli fault $\tilde{\mathbf F}$, a Pauli fault $\tilde{\mathbf F}''$ with $\mathrm{supp}(\tilde{\mathbf F}'')\subseteq\mathrm{supp}(\tilde{\mathbf F}')$, and a postselection $\tilde\zeta'$. $A_{t'}\subseteq N'$ is the set of blocks with swaps in window $t'$.
--
--   **Claim 7.17.** For every $t'\in[T'']$, the state $\tilde{\mathcal Q}_{\le Tt'}[\tilde{\mathbf F}'',\tilde\zeta']\otimes I_\ell(\tilde\sigma)$ is a linear combination of states $(\tilde P_{t'}\circ\mathrm{Enc}^{\sqcup N'}\circ(\phi^{-1}_{q,q'})^{\sqcup N'}\circ\mathcal Q''_{\le t'}[\mathbf F',\zeta'])\otimes I_\ell(\sigma')$, where:
--   * $\sigma'$ is an $\mathcal E''_{\rm in}\sqcup[\ell]$-deviation of $(\mathrm{Enc}'\circ\phi^{\sqcup k_{\rm in}})\otimes I_\ell(\tilde\rho)$, with $\mathcal E''_{\rm in}=2^{[n'_{\rm in}]}|_{\ge\lambda''_{\rm in}}$;
--   * $\mathbf F'$ is an $\mathcal E''_{{\rm run},<t'}:=\mathcal E''_{\rm run}\sqcup2^{N'\times\{t',\dots,T''\}}$-avoiding Pauli fault for $\mathcal Q''_{\le t'}$, with $\mathcal E''_{\rm run}=2^{N'}|^{\sqcup T''}_{\ge\lambda''_{\rm run}}$;
--   * $\zeta'$ is a postselection for $\mathcal Q''_{\le t'}$;
--   * $\tilde P_{t'}$ is a Pauli superoperator on $[n]^u\times N'$ satisfying (81):
--     * $|\mathrm{supp}(\tilde P_{t'})\setminus([n]^u\times A_{t'})|<\eta_{\min}(u,n)\,T\,\tilde\lambda_{\rm run}$;
--     * $|\mathrm{supp}(\tilde P_{t'})\cap([n]^u\times\{b\})|<\lambda_{\rm out}$ for all $b\in N'\setminus A_{t'}$, where $\lambda_{\rm out}=\lambda_{\min}(u,n,\lambda_{\rm run})$.
--
--   Differences from the source:
--   - reading: µ(u, n, d_1) and λ̄_run, η_min, λ_min of Theorem 6.1 with the absolute exponent η of Proposition 3.3 → every η > 0 with HasFillingBound η, quantified first; reason: Proposition 3.3 only asserts that some absolute η exists; quantifying over every admissible η specializes to it (as in missions III-V)
--   - generalization: C(q, u, n, k, K) the codes of Theorem 6.1 (Definition 6.9 applied to the family of Lemma 6.7) → C₀|_K (restrictCode C₀ K) for any family 𝒞 suitable for fault tolerance with parameters (q, u, n, ⌊n/8⌋, d_i = (n/8)^i) and any C₀ ∈ C^{[u]}; reason: the family of Lemma 6.7 is suitable, so this specializes to the source; mission V states Section 6.3 the same way, and Lean cannot name the construction inside a proof
--   - encoding: a fixed isomorphism K ≅ [κ] composed with ϕ_{q,q'} : F_q^κ ≅ F_{q'} → φ : (↥K → F) ≃ₗ[F] F', universally quantified; reason: the composite is an arbitrary F_q-linear isomorphism F_q^K ≅ F_{q'}; the statement holds for every choice
--   - generalization: T as in Definition 7.6 and λ_run ∈ [0, λ̄_run/η_T] (which gives (58) by (57)) → any T ≥ T₁ + T₂ (+3) for the gadgets and any λ_run ∈ [0, λ̄_run] satisfying (58); reason: the proof uses λ_run ≤ λ̄_run/η_T only to obtain (58) (p. 103, 'therefore Equation (58) holds'); Definition 7.6's T and λ_run ≤ λ̄_run/η_T satisfy these hypotheses, so the statement specializes to the source
--   - generalization: Q̃ built from the circuits Q_{G,D_in,D_out,T} of Definition 7.6 (with the gadgets 'given by' Theorem 6.1) → Q̃ = substCircuit built from any SimGadgets S whose gadgets have the guarantees of Theorem 6.1 that Lemma 7.9 assumes (IsUniformMending, gate set G, inputs/outputs N₀ resp. N₁, T₁ + T₂ (+3) ≤ T) and any Enc₀, x_min satisfying (54)-(55); reason: Definition 7.6 is a choice among these ingredients (as in Lemma 7.9 (B)); the claim covers every choice, in particular the paper's
--   - reading: a set N with |N| = O(n)^u such that every Q_{G,D_in,D_out,T} acts on a subset of N^{⊔b̄}; between gadgets the qudits are labelled [n]^u × N' → N = N₀ ⊔ (N₁ ⊔ A₁) with N₀ ≅ N₁ ≅ [n]^u, the Item-2 gadget on (N₀ ⊔ N'₁)^{⊔b̄} and every Item-1 gadget on N^{⊔b̄} with inputs/outputs N₀^{⊔b̄}; block b's data sits on N₀ or N₁ according to homeFlag (flipped by every CF_{Z,*} gadget), and the data qudits at the end of window t' are dataEmb t'; reason: a CF_{Z,*} gadget has inputs N₀ and outputs N₁ ≠ N₀ (Definition 7.6, Item 2), so the page's single labelling cannot hold literally; tracking the data location is a relabelling of qudits and adds no gate
--   - correction: Q'': a CF_{X,*} gate G is replaced by H^{⊗b̄} ∘ G ∘ (H†)^{⊗b̄} → H^{⊗b̄} ∘ CF_{Z,f} ∘ (H†)^{⊗b̄} for G = CF_{X,f} (tripleLayers); reason: typo: Q'' uses gate set {H*, X*, Z*, CX*, CCX*, Init*, CF_{Z,*}} (p. 99), and CF_{X,f} = H CF_{Z,f} H† (Definition 3.13), so the middle gate is CF_{Z,f}; literally H ∘ CF_{X,f} ∘ H† would not simulate Q'
--   - encoding: the layers of Q' (Q' uses gate set G) → explicit layers `layers` of Q' with disjoint gates, Q'.step t ζ = layerSup (layers t) ζ and the postselection blocks partitioning M'; reason: the body of UsesGateSet with its witness named, so that Q'' and Q̃ can be built from it
--   - reading: σ̃ a Pauli Ẽ_in ⊔ [ℓ]-deviation of Ẽnc_in ⊗ I_ℓ(ρ̃), written σ̃ = (P̃₀ ∘ Ẽnc_in) ⊗ I_ℓ(ρ̃) with |P̃₀| < λ̃_in (78) → σ̃ = (P̃₀ ⊗ I_ℓ)(Ẽnc_in ⊗ I_ℓ(ρ̃ ⊗ 1)) with P̃₀ a Pauli superoperator on V'_in × [n]^u whose support avoids 2^{[ñ_in]}|_{≥λ̃_in}, λ̃_in = λ_max λ''_in/6; reason: this is Equation (78), with no error on the external system (as in Claims 7.10-7.12)
--   - reading: a (non-extended) Pauli fault F̃'' with supp(F̃'') ⊆ supp(F̃'), where F̃' may include a superoperator F̃'_0 before the first time step → a Pauli fault F̃'' for Q̃ with faultSupp(F̃'') ⊆ swapSupport at times 1, …, T̃, together with a Pauli P̃' on the input qudits whose support lies in swapSupport at time 0, applied to σ̃ before the run; reason: the decomposition of F̃' into Paulis (p. 102) yields a time-0 Pauli on Ñ; on the non-input qudits it acts before their initialization, so only its part on the input qudits matters
--   - encoding: supp(F̃') per cases 1(a)-2(b), (N₀ ⊔ N'₁) × {b} in case 2 → swapSupport (Set of (qudit, paper time) pairs), with (N₀ ⊔ N'₁) × {b} = N × {b}; reason: only the Ñ-part of each superoperator of F̃' counts (Definition 3.29); in this encoding N = N₀ ⊔ N'₁, so no qudit of N × {b} is ignored
--   - encoding: Ñ = N × N', time steps 1, …, T̃ → N' × N (outer index first), time index τ − 1 for paper time τ; reason: as in Definition 7.13's concatenated code
--   - correction: E''_run,<t' := E''_run ⊔ 2^{N'×{t',…,T''}} → badPow (2^{N'}|_{≥λ'_run/3}) T'' ∪ {nonempty e ⊆ N' × {t', …, T''}} (no fault at times ≥ t'); reason: 2^{N'×{t',…,T''}} contains ∅, which no set avoids (Definition 3.21), so no F' would exist and the claim would be false; the proof's F' = (F'_1, …, F'_{t'−1}, I) (p. 104) has no fault at times ≥ t', the same reading as Definition 7.8's 2^S (DISPROOF.md)
--   - correction: λ_out = λ_in(u, n, λ_run) ≤ λ_max(u, n)/3 (p. 103) → λ_out = λ_min(u, n, λ_run) (lamMin η u n lamRun); reason: typo: D_out of Definition 7.6 has E_out = 2^{[n]^u}|_{≥λ_min(u,n,λ_run)}, and (82)-(83) bound the weight by η_min λ_run = λ_min; the inequality λ_out ≤ λ_in/3 is a remark, not a hypothesis
--   - reading: the state Q̃_{≤Tt'}[F̃'', ζ̃'] ⊗ I_ℓ(σ̃) (of all qudits Ñ) → its partial trace onto the data qudits dataEmb t' ≅ [n]^u × N' (and [ℓ]); reason: the right-hand side is a state on [n]^u × N' only; the other qudits of Ñ are ancillas of the gadgets
--   - encoding: σ' (q'-dimensional qudits V'_in with ℓ external q-dimensional qudits) and (ϕ^{-1})^{⊔N'} ∘ Q''_{≤t'}[F', ζ'] → σ'' = ϕ^{-1}(σ') over F_q on (Σ _ : V'_in, K) ⊔ [ℓ], spanned by phiTensor(P' ∘ Enc')(ρ̃) with P' a Pauli over F_{q'} avoiding E''_in; phiPartialRun Q'' F' ζ' φ (w+1) σ''; reason: an operator mixing q'- and q-dimensional qudits is written through the fixed isomorphism ϕ; (ϕ^{-1} ∘ Q'' ∘ ϕ) ⊗ I_ℓ applied to ϕ^{-1}(σ') is (ϕ^{-1} ∘ Q'') ⊗ I_ℓ (σ')
--   - encoding: linear combination of states → Submodule.span ℂ; reason: literal
--   - encoding: Enc^{⊔N'} → encodeExt of unionCode (fun _ : N' => C₀|_K) with gauge operator 1; reason: Definition 3.26
--   - encoding: D'_α a decorated CSS non-subsystem code (k' = 0, so "Γ is trivial", Definition 3.23, p. 27) → D'_in.Γ = {1} and D'_out.Γ = {1} (DecoratedCode with gauge register Empty); reason: Definition 3.23 makes Γ trivial for non-subsystem codes; the Lean structure carries a Γ field, which is fixed to the trivial {1} (Γ = ∅ would make the hypothesis on Q' vacuous)
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Claim 7.17, p. 103; proof of Lemma 7.15, pp. 99-104

import Mathlib
import Definitions.hex_e5.hex_10.Def_AdvFTQC_AlphabetReduction_Composition

open scoped BigOperators Matrix

namespace AdvFTQC.AlphabetReduction

open Classical in
/-- **Claim 7.17** (in the proof of Lemma 7.15; arXiv:2608.16857v2, p. 103).

**Setting.** As in Claim 7.16: `Q''`, `Q̃`, `σ̃ = (P̃₀ ∘ Ẽnc_in) ⊗ I_ℓ(ρ̃)` (78), the `Ẽ_run`-avoiding Pauli
fault `F̃`, a Pauli fault `F̃''` with `supp(F̃'') ⊆ supp(F̃')` (time-0 part `P̃'`), and a postselection `ζ̃'`.

**Claim.** Let `t' ∈ [T'']` (index `w`, `t' = w + 1`). Consider the state
`Q̃_{≤Tt'}[F̃'', ζ̃'] ⊗ I_ℓ(σ̃)` of the data qudits `[n]^u × N'` (and `[ℓ]`) at the end of window `t'`.
It is a linear combination of states `(P̃_{t'} ∘ Enc^{⊔N'} ∘ (ϕ^{-1})^{⊔N'} ∘ Q''_{≤t'}[F', ζ']) ⊗ I_ℓ(σ')`
such that:
* `σ'` is an `E''_in ⊔ [ℓ]`-deviation of `(Enc' ∘ ϕ^{⊔k_in}) ⊗ I_ℓ(ρ̃)`, with
  `E''_in = 2^{[n'_in]}|_{≥λ''_in}` and `λ''_in = λ'_in − λ'_run/3`. In Lean it is written over `F_q`
  through `ϕ` (`σ''`).
* `F'` is a Pauli fault for `Q''_{≤t'}` that avoids `E''_run,<t' = E''_run ⊔ 2^{N' × {t', …, T''}}`, with
  `E''_run = 2^{N'}|^{⊔T''}_{≥λ'_run/3}`. The second family is read as "no fault at times `≥ t'`".
* `ζ'` is a postselection for `Q''`.
* `P̃_{t'}` is a Pauli superoperator on `[n]^u × N'` satisfying (81):
  * `|supp(P̃_{t'}) ∖ ([n]^u × A_{t'})| < η_min(u, n) T λ̃_run`;
  * `|supp(P̃_{t'}) ∩ ([n]^u × {b})| < λ_out = λ_min(u, n, λ_run)` for all `b ∈ N' ∖ A_{t'}`.
The outer codes `D'_α` are non-subsystem, so their allowed gauge states are trivial, `Γ = {1}`
(Definition 3.23: "If k′ = 0, then Γ is trivial"). -/
theorem claim_7_17 (η : ℝ) (hη : 0 < η) (hfill : HasFillingBound η)
    {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F'] [DecidableEq F']
    [Algebra F F'] (u n : ℕ) (hu : 4 ≤ u) (hn : 8 ≤ n)
    (q₀ : ℕ) (hq₀ : IsPrimePow q₀) (hq₀n : n ≤ q₀) (n' : Fin u → ℕ) (hn' : ∀ i, n ≤ n' i)
    (hF : Fintype.card F = q₀ ^ ∏ i, n' i) (κ : ℕ) (hκ1 : 1 ≤ κ)
    (hκ : (κ : ℝ) ≤ ((n / 8 : ℕ) : ℝ) ^ ((u : ℝ) / 3) / 4)
    (hF' : Fintype.card F' = Fintype.card F ^ κ)
    (𝒞 : Fin u → Set (EncodedCode F (Fin n) (Fin (n / 8)) Empty)) (hsuit : IsSuitableFT 𝒞 (dPar n))
    (K₀' : Type) [Fintype K₀'] [DecidableEq K₀']
    (C₀ : EncodedCode F (Fin u → Fin n) (Fin u → Fin (n / 8)) K₀') (hC₀ : InFam 𝒞 id C₀)
    (K : Finset (Fin u → Fin (n / 8))) (hK : K.card = κ) (φ : (↥K → F) ≃ₗ[F] F')
    -- the time `T` of Definition 7.6 and `λ_run`
    (T : ℕ) (lamRun : ℝ) (hlam0 : 0 ≤ lamRun) (hlam : lamRun ≤ lamBarRun η u n)
    (h58 : lamMin η u n lamRun + T * lamRun ≤ lamMax u n)
    -- the ingredients of Definition 7.6 (as given by Theorem 6.1)
    (A₁ : Type) [Fintype A₁] [DecidableEq A₁]
    (S : SimGadgets F F' (Fin u → Fin n) A₁ ↥K)
    (hS₁T : ∀ G, S.T₁ G + S.T₂ G ≤ T)
    (hS₁in : ∀ G, (S.Q₁ G).inE = n0Emb G.arity) (hS₁out : ∀ G, (S.Q₁ G).outE = (S.Q₂ G).inE)
    (hS₂out : ∀ G, (S.Q₂ G).outE = n0Emb G.arity)
    (hS₁G : ∀ G, (S.Q₁ G).UsesGateSet IsGateG) (hS₂G : ∀ G, (S.Q₂ G).UsesGateSet IsGateG)
    (hS₁ : ∀ G, IsUniformMending (S.Q₁ G) (lamBarRun η u n) (simCodePow C₀ K G.arity (lamMax u n))
      (fun l => simCodePow C₀ K G.arity (lamMin η u n l))
      {conjOp (phiLabels (Fin G.arity) φ) (phiLabels (Fin G.arity) φ) G.sup})
    (hS₂ : ∀ G, IsUniformMending (S.Q₂ G) (lamBarRun η u n) (simCodePow C₀ K G.arity (lamMax u n))
      (fun l => simCodePow C₀ K G.arity (lamMin η u n l)) {LinearMap.id})
    (hcT : S.cT₁ + S.cT₂ + 3 ≤ T)
    (hcQ₁in : S.cQ₁.inE = Function.Embedding.inl) (hcQ₁out : S.cQ₁.outE = Function.Embedding.inl)
    (hcQ₂in : S.cQ₂.inE = Function.Embedding.inl) (hcQ₂out : S.cQ₂.outE = Function.Embedding.inl)
    (hcQ₁G : S.cQ₁.UsesGateSet IsGateG) (hcQ₂G : S.cQ₂.UsesGateSet IsGateG)
    (hcQ₁ : IsUniformMending S.cQ₁ (lamBarRun η u n) (simCode C₀ K (lamMax u n))
      (fun l => simCode C₀ K (lamMin η u n l)) {AdvFTQC.Gadgets.initZ ↥K})
    (hcQ₂ : IsUniformMending S.cQ₂ (lamBarRun η u n) (simCode C₀ K (lamMax u n))
      (fun l => simCode C₀ K (lamMin η u n l)) {LinearMap.id})
    (hEnc0 : IsEnc0 (restrictCode C₀ K) S.Enc0) (hxmin : IsXmin (restrictCode C₀ K) S.xmin)
    -- the outer codes and the fault-tolerant gadget `Q'` over `F_{q'}`
    (V'in K'in V'out K'out : Type) [Fintype V'in] [DecidableEq V'in] [Fintype K'in]
    [DecidableEq K'in] [Fintype V'out] [DecidableEq V'out] [Fintype K'out] [DecidableEq K'out]
    (D'in : DecoratedCode F' V'in K'in Empty) (D'out : DecoratedCode F' V'out K'out Empty)
    (lam'in lam'out : ℝ) (hlam'in : 0 ≤ lam'in) (hlam'out : 0 ≤ lam'out)
    (hD'inE : D'in.E = atLeast (allSubsets V'in) lam'in)
    (hD'outE : D'out.E = atLeast (allSubsets V'out) lam'out)
    (hD'in : D'in.toCSSCode.IsNonSubsystem) (hD'out : D'out.toCSSCode.IsNonSubsystem)
    (hD'inΓ : D'in.Γ = {1}) (hD'outΓ : D'out.Γ = {1})
    (lam'run : ℝ) (hlam'run : 0 ≤ lam'run)
    (N' : Type) [Fintype N'] [DecidableEq N'] (M' : Type) (T' : ℕ)
    (Q' : Circuit F' N' V'in V'out M' T') (Ob' : Set (AdvFTQC.Gadgets.SupOp F' K'in K'out))
    (layers : Fin T' → List (Gate F' N' M'))
    (hlayD : ∀ t, (layers t).Pairwise fun g h => Disjoint g.qudits h.qudits)
    (hlayS : ∀ t ζ, Q'.step t ζ = layerSup (layers t) ζ)
    (hlayM : ∀ x : M', ∃! p : Σ t : Fin T', Fin (layers t).length,
      x ∈ ((layers p.1).get p.2).postCoords)
    (hQ' : IsFTGadget Q' (badPow (atLeast (allSubsets N') lam'run) T') D'in D'out Ob')
    -- `λ̃_run` (Equation (73))
    (lamTilRun : ℝ)
    (h73 : lamTilRun ≤ lamRun * min (lam'in - lam'run / 3) (lam'run / 3) / (18 * T))
    -- the input `σ̃ = (P̃₀ ∘ Ẽnc_in) ⊗ I_ℓ(ρ̃)` (Equation (78))
    (ℓ : ℕ) (ρt : AdvFTQC.Gadgets.Op F ((K'in × ↥K) ⊕ Fin ℓ))
    (P0 : AdvFTQC.Gadgets.SupOp F (V'in × (Fin u → Fin n)) (V'in × (Fin u → Fin n))) (hP0 : AdvFTQC.Gadgets.IsPauliSup P0)
    (hP0w : IsAvoiding (atLeast (allSubsets _) (lamMax u n * (lam'in - lam'run / 3) / 6))
      (AdvFTQC.Gadgets.supSupp P0))
    -- the `Ẽ_run`-avoiding Pauli fault `F̃` for `Q̃`
    (Ft : Fin (T * (3 * T' + 1)) →
      AdvFTQC.Gadgets.SupOp F (N' × ((Fin u → Fin n) ⊕ ((Fin u → Fin n) ⊕ A₁)))
        (N' × ((Fin u → Fin n) ⊕ ((Fin u → Fin n) ⊕ A₁))))
    (hFtP : IsPauliFault Ft)
    (hFt : IsAvoidingFault (badPow (atLeast (allSubsets _) lamTilRun) (T * (3 * T' + 1))) Ft)
    -- a Pauli fault `F̃''` with `supp(F̃'') ⊆ supp(F̃')`, with its pre-step part `P̃'` on the inputs
    (Pre : AdvFTQC.Gadgets.SupOp F (V'in × (Fin u → Fin n)) (V'in × (Fin u → Fin n))) (hPre : AdvFTQC.Gadgets.IsPauliSup Pre)
    (hPreS : ∀ y ∈ AdvFTQC.Gadgets.supSupp Pre,
      (((S.substCircuit φ T Q'.inE Q'.outE (tripleLayers layers (Set.range Q'.outE))).inE y), 0) ∈
        swapSupport (T := T) S.cT₁ S.cT₂ (tripleLayers layers (Set.range Q'.outE)) Ft lamRun)
    (Ftt : Fin (T * (3 * T' + 1)) →
      AdvFTQC.Gadgets.SupOp F (N' × ((Fin u → Fin n) ⊕ ((Fin u → Fin n) ⊕ A₁)))
        (N' × ((Fin u → Fin n) ⊕ ((Fin u → Fin n) ⊕ A₁))))
    (hFttP : IsPauliFault Ftt)
    (hFttS : ∀ p ∈ faultSupp Ftt, (p.1, p.2.val + 1) ∈
      swapSupport (T := T) S.cT₁ S.cT₂ (tripleLayers layers (Set.range Q'.outE)) Ft lamRun)
    (ζt : S.SubstPost (tripleLayers layers (Set.range Q'.outE)) → ℂ) :
    ∀ w : Fin (3 * T' + 1),
      ptraceTo ((dataEmb (tripleLayers layers (Set.range Q'.outE)) (w.val + 1)).sumMap
          (Function.Embedding.refl (Fin ℓ)))
        ((S.substCircuit φ T Q'.inE Q'.outE (tripleLayers layers (Set.range Q'.outE))).partialRun Ftt ζt (Fin ℓ) (T * (w.val + 1))
          (AdvFTQC.Gadgets.tensorId Pre (Fin ℓ) (AdvFTQC.Gadgets.tensorId P0 (Fin ℓ)
          ((⟨concatCode (restrictCode C₀ K) D'in.toEncodedCode φ, {1},
            atLeast (allSubsets _) (lamMax u n * (lam'in - lam'run / 3) / 6)⟩ :
            DecoratedCode F (V'in × (Fin u → Fin n)) (K'in × ↥K) Empty).encodeExt (Fin ℓ) ρt 1)))) ∈
      Submodule.span ℂ {τ | ∃ (Pt : AdvFTQC.Gadgets.SupOp F (Σ _ : N', Fin u → Fin n) (Σ _ : N', Fin u → Fin n))
          (σ'' : AdvFTQC.Gadgets.Op F ((Σ _ : V'in, ↥K) ⊕ Fin ℓ)) (F'' : Fin (3 * T' + 1) → AdvFTQC.Gadgets.SupOp F' N' N')
          (ζ' : M' → ℂ),
        σ'' ∈ Submodule.span ℂ {τ' | ∃ P' : AdvFTQC.Gadgets.SupOp F' V'in V'in, AdvFTQC.Gadgets.IsPauliSup P' ∧
            IsAvoiding (atLeast (allSubsets V'in) (lam'in - lam'run / 3)) (AdvFTQC.Gadgets.supSupp P') ∧
            τ' = phiTensor (phiLabelsProd K'in φ) (phiLabels V'in φ)
              (P' ∘ₗ encLin D'in.toEncodedCode) (Fin ℓ) ρt} ∧
        IsPauliFault F'' ∧
        IsAvoidingFault (badPow (atLeast (allSubsets N') (lam'run / 3)) (3 * T' + 1) ∪
          {e | e.Nonempty ∧ ∀ p ∈ e, w.val ≤ p.2.val}) F'' ∧
        AdvFTQC.Gadgets.IsPauliSup Pt ∧
        (((AdvFTQC.Gadgets.supSupp Pt).filter fun p =>
            p.1 ∉ badBlocks (T := T) (tripleLayers layers (Set.range Q'.outE)) Ft lamRun w).card :
          ℝ) < etaMin η u n * T * lamTilRun ∧
        (∀ b, b ∉ badBlocks (T := T) (tripleLayers layers (Set.range Q'.outE)) Ft lamRun w →
          (((AdvFTQC.Gadgets.supSupp Pt).filter fun p => p.1 = b).card : ℝ) < lamMin η u n lamRun) ∧
        τ = AdvFTQC.Gadgets.tensorId Pt (Fin ℓ) ((unionCode fun _ : N' => simCode C₀ K 0).encodeExt (Fin ℓ)
          (phiPartialRun (tripleCircuit Q' layers) F'' ζ' φ (Fin ℓ) (w.val + 1) σ'') 1)} := by sorry

end AdvFTQC.AlphabetReduction
