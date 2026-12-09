-- Prove2me | Theorems.hex_f3.hex_c1.Thm_AdvFTQC_ErrorCorrection_lemma_5_2
-- name    : AdvFTQC.ErrorCorrection.lemma_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T08:13:54.672355+00:00
-- url     : https://prove2.me/theorems/f3c11dd5-6e98-5f29-904a-71a7c3f7b424
-- title:
--   Lemma 5.2 — single-shot mending fault-tolerant error-correction gadget on subsystem product codes, with $\lambda_{\rm out}=10n(1+2\mu u)(1+un^2)\lambda_{\rm run}$
-- statement:
--   Let $\eta>0$ be an exponent for which Proposition 3.3 holds and $\mu=\mu(u,n,d)$ the filling constant. Let $u,n,d$ be positive integers; for $i\in[u]$ let $C^i=(C^i_X,C^i_Z)$ be an $[[n,k_i]]_q$ CSS non-subsystem code with CSS encoding map $\mathrm{Enc}_i:\mathbb F_q^{k_i}\to C^i_Z/C^{i\perp}_X$ such that the classical codes $C^i_X,C^i_Z$ have distance $\ge d$. Let $N=\prod_i[n]$, $K=\prod_i[k_i]$, and $C=\bigotimes_iC^i$ the $[[|N|,|K|,D]]_q$ subsystem product code with product encoding map $\mathrm{Enc}:\mathbb F_q^K\oplus\mathbb F_q^{K'}\to(C_Z+C_X^\perp)/(C_Z\cap C_X^\perp)$. For $\lambda_{\rm in},\lambda_{\rm run}\ge0$ with
--   $$2\lambda_{\rm in}+4n(1+\mu u)(1+un^2)\lambda_{\rm run}<D,\qquad(11)$$
--   let $\lambda_{\rm out}=10n(1+2\mu u)(1+un^2)\lambda_{\rm run}$ (12) and
--   $D_{\rm in}=(C,\mathrm{Enc},\Gamma_{\rm in}=\mathbb C^{\mathbb F_q^{K'}\times\mathbb F_q^{K'}},2^N|_{\ge\lambda_{\rm in}})$, $D_{\rm out}=(C,\mathrm{Enc},\Gamma_{\rm out}=\{|0^{K'}\rangle\langle0^{K'}|\},2^N|_{\ge\lambda_{\rm out}})$. Then there is a quantum circuit $\mathcal Q$ using gate set $\{CX_*,\mathrm{Init}_*,CF_*\}$, space $|N'|\le(u+1)n^u$ and time $T\le2(3+un^2)$ such that $(\mathcal Q,2^{N'}|^{\sqcup T}_{\ge\lambda_{\rm run}},D_{\rm in},D_{\rm out})$ is a mending fault-tolerant gadget for the $|K|$-qudit identity channel $\bar{\mathcal O}=I_K$.
--
--   **Formalization Note** The distance $D$ is $C$'s distance in $\mathbb N_\infty$ and (11) is compared in $[0,\infty]$ (`ENNReal.ofReal` of the left side, which is $\ge0$). $\Gamma_{\rm out}$ is `initState (fun _ => false)` $=|0^{K'}\rangle\langle0^{K'}|$. The circuit is existential; its construction (Algorithm 2 for $X$, then for $Z$) is the item `ErrCorr`.
--
--   Differences from the source:
--   - reading: u, n, d ∈ ℕ (the paper does not define ℕ; it writes [n] = {1, …, n}, and its informal Definition 2.3 (p. 11) writes u ∈ ℕ and ℓ_i ∈ ℕ where Definition 4.1 (p. 33) has positive integers u and ℓ_i) → the parameters are positive integers (1 ≤ u, 1 ≤ n, 1 ≤ d); reason: the statement is false at the zero corners, so ℕ is read as the positive integers: at n = 0 with u ≥ 1, K is empty, D = ∞ in Lean, so (11) holds, λ_out = 0, the only E_out-deviation is 0, and the mending condition fails for any nonzero input; µ(u, n, 0) is undefined; u = 0 is excluded by the same reading (there C is a single unencoded qudit and the lemma may hold, but the paper builds its product codes from u ≥ 1 factors)
--   - reading: µ = µ(u, n, d) is the filling constant of Proposition 3.3 with its absolute constant η → the statement is proved for every η > 0 for which the conclusion of Proposition 3.3 holds (hypotheses hη, hfill : HasFillingBound η); reason: Proposition 3.3 only asserts that some such η exists; quantifying over every admissible η is the paper's use of µ and specializes to the η of Proposition 3.3
--   - reading: Q uses gate set {CX*, Init*, CF*}: each Q_t is a tensor product of gates of the set on disjoint qudits → UsesGateSet IsCXInitCF: each step is a product of gates of the set on pairwise disjoint qudits, qudits not acted on are idle, and the CF postselection blocks partition the postselection coordinates M; reason: Definition 3.18 does not mention idle qudits, but the paper's own circuits (Algorithm 1, step 1) leave qudits idle
--   - encoding: a quantum circuit Q using space N' and time T → existential finite qudit type N' with N ↪ N', time T : ℕ, postselection coordinates M, and Q : Circuit F N' I O M T; reason: Lean convention for "there exists a circuit"; the identification of N_in, N_out with the code qudits is the embedding of Definition 3.27
--   - encoding: D the distance of C and (11) 2λ_in + 4n(1 + µu)(1 + un²)λ_run < D → ENNReal.ofReal (2λ_in + 4n(1 + µu)(1 + un²)λ_run) < C.dist with C.dist ∈ ℕ∞; reason: the left side is ≥ 0, so this is (11) for finite D; when |K| = 0 the paper's D is undefined and the Lean value ∞ makes (11) hold
--   - encoding: Ō = I_K, the |K|-qudit identity channel → {LinearMap.id}; reason: the identity superoperator on K
--   - encoding: ℓ ∈ ℕ, the size of the external system [ℓ] (Definition 3.27; Claim 5.3) → ℓ ranges over all of ℕ, including ℓ = 0 (no external system); reason: under the positive-integer reading of ℕ this adds the instance ℓ = 0, which follows from ℓ = 1 by adjoining one external qudit in the state |0⟩⟨0| and contracting the output with ⟨0|·|0⟩ on it (Pauli deviations map to Pauli deviations); no instance changes
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 5.2, p. 38

import Mathlib
import Definitions.hex_11.hex_ec.Def_AdvFTQC_ErrorCorrection_GateSet
import Definitions.hex_9a.hex_be.Def_AdvFTQC_ErrorCorrection_Filling
import Definitions.hex_e6.hex_8b.Def_AdvFTQC_ErrorCorrection_FaultTolerance

open scoped BigOperators Matrix ENNReal

namespace AdvFTQC.ErrorCorrection

/-- **Lemma 5.2** (single-shot error correction on subsystem product codes; arXiv:2608.16857v2,
p. 38). Let `η > 0` be an exponent for which Proposition 3.3 holds and `µ = µ(u, n, d)` the filling
constant. Let `u, n, d` be positive integers and, for `i ∈ [u]`, `C^i = (C^i_X, C^i_Z)` an
`[[n, k_i]]_q` CSS non-subsystem code with CSS encoding map `Enc_i` whose classical codes
`C^i_X, C^i_Z` have distance `≥ d`. Let `N = [n]^u`, `K = ∏_i [k_i]`, and `C = ⊗_i C^i` the
`[[|N|, |K|, D]]_q` subsystem product code with product encoding map `Enc`. For `λ_in, λ_run ≥ 0`
with `2λ_in + 4n(1 + µu)(1 + un²) λ_run < D` (11), let `λ_out = 10n(1 + 2µu)(1 + un²) λ_run` (12),
`D_in = (C, Enc, Γ_in = all operators on F_q^{K'}, 2^N|_{≥λ_in})` and
`D_out = (C, Enc, {|0^{K'}⟩⟨0^{K'}|}, 2^N|_{≥λ_out})`. Then there is a quantum circuit `Q` using gate
set `{CX*, Init*, CF*}`, space `|N'| ≤ (u + 1)n^u` and time `T ≤ 2(3 + un²)` such that
`(Q, 2^{N'}|^{⊔T}_{≥λ_run}, D_in, D_out)` is a mending fault-tolerant gadget for the identity
channel `I_K`. -/
theorem lemma_5_2 (η : ℝ) (hη : 0 < η) (hfill : HasFillingBound η)
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (u n d : ℕ) (hu : 1 ≤ u) (hn : 1 ≤ n) (hd : 1 ≤ d) (k : Fin u → ℕ)
    (Ci : ∀ i, EncodedCode F (Fin n) (Fin (k i)) Empty)
    (hCiX : ∀ i, (d : ℕ∞) ≤ AdvFTQC.Codes.codeDistance (Ci i).CX)
    (hCiZ : ∀ i, (d : ℕ∞) ≤ AdvFTQC.Codes.codeDistance (Ci i).CZ)
    {K' : Type} [Fintype K'] [DecidableEq K']
    (C : EncodedCode F (Fin u → Fin n) (∀ i, Fin (k i)) K') (hC : IsProductEncoding Ci C)
    (lamIn lamRun : ℝ) (hIn : 0 ≤ lamIn) (hRun : 0 ≤ lamRun)
    (h11 : ENNReal.ofReal (2 * lamIn + 4 * n * (1 + fillingConst η u n d * u) * (1 + u * n ^ 2) *
      lamRun) < (C.dist : ℝ≥0∞)) :
    ∃ (N' : Type) (_ : Fintype N') (_ : DecidableEq N') (M : Type) (T : ℕ)
      (Q : Circuit F N' (Fin u → Fin n) (Fin u → Fin n) M T),
      Q.UsesGateSet IsCXInitCF ∧ Fintype.card N' ≤ (u + 1) * n ^ u ∧ T ≤ 2 * (3 + u * n ^ 2) ∧
      IsMending Q (badPow (atLeast (allSubsets N') lamRun) T)
        (⟨C, Set.univ, atLeast (allSubsets _) lamIn⟩ : DecoratedCode F _ _ _)
        (⟨C, {AdvFTQC.Gadgets.initState (fun _ => false)}, atLeast (allSubsets _)
          (10 * n * (1 + 2 * fillingConst η u n d * u) * (1 + u * n ^ 2) * lamRun)⟩ :
          DecoratedCode F _ _ _)
        {LinearMap.id} := by sorry

end AdvFTQC.ErrorCorrection
