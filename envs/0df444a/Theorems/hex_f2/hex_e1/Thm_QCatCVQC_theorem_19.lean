-- Prove2me | Theorems.hex_f2.hex_e1.Thm_QCatCVQC_theorem_19
-- name    : QCatCVQC.theorem_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:26.3646+00:00
-- url     : https://prove2.me/theorems/f2e151d4-445d-5ba3-8b26-548fd3dba98a
-- title:
--   Theorem 19 — ε-non-destructive compiler (Construction 6)
-- statement:
--   Let $\mathcal L\in\mathsf{QMA}_{a,b}$, $(P,V)$ a CVQC w.r.t. $V_{\mathsf{QMA}}$ and $(P',V')$ a CVQC that is $(1-2^{-\lambda})$-gentle w.r.t. $(P,V)$. For $0<\epsilon\le1$ with $\tfrac32\sqrt{2\delta}\le2\epsilon$, $\delta=2^{-\lambda}$, Construction 6 (estimate, interact, repair) gives a CVQC $(P'',V'')$ with
--
--   * **quality preservation with loss $4\epsilon$**: a negligible $\mu$ such that for every $x\in\mathcal L_{yes}$, $p\ge a+4\epsilon$ and $\rho\in\mathsf{Repairable}_{p,\epsilon}(x)$, $\Pr[\rho_h\in\mathsf{Repairable}_{p-4\epsilon,\epsilon}(x)]\ge1-\mu(\lambda)$;
--   * soundness $s+\mathrm{negl}$ (testable: $(\eta,s+\mathrm{negl})$ with the same $\eta$);
--   * completeness $c-\mathrm{negl}$ for these repairable witnesses;
--   * communication and computation larger by a factor $\mathrm{poly}(\lambda)$, expected prover computation larger by an additive $\mathrm{poly}(|x|,\lambda,1/\epsilon)$;
--   * a $(d,s,\delta)$ testable argument of knowledge becomes $(d+1,s+\mathrm{negl},\delta-\mathrm{negl})$.
--
--   Differences from the source:
--   - reading: Construction 6 (its honest prover and verifier) → the verifier of Construction 6 exactly; existence of an efficient honest prover for it; reason: Construction 6's honest prover uses implementation subroutines (reversible circuits for PPT predicates, state preparations) fixed only up to approximation; the verifier, which carries soundness, is defined exactly
--   - encoding: QPT cheating provers, extractors and distinguishers (with quantum advice) → circuits over a fixed finite universal gate set G (containing I, X, CNOT, closed under adjoints); cheating provers are families of strategies indexed by (λ, x) of size polynomial in λ+|x|; reason: the standard non-uniform post-quantum model; for guarantees uniform over the allowed instances, indexing by x is equivalent to reading x
--   - encoding: QPT honest algorithms → hypothesis IsUniversal G on the gate set; reason: efficient honest provers are built over a universal gate set
--   - reading: instance quantifiers → instances with |x| ≤ q(λ) for a fixed polynomial q; reason: the convention of Section 3.4 (p. 17)
--   - reading: computational soundness s (soundness error negl(λ)) → acceptance at most s + ν_{P*}(λ) with ν negligible for each QPT prover; reason: computational guarantees allow a negligible loss depending on the efficient prover (p. 44); s + negl and s denote the same predicate
--   - generalization: hypothesis: (η, s)-testable soundness (Definition 7, every λ) → required only for sufficiently large λ (a threshold per prover); reason: weaker hypothesis; Definition 7 implies it, so the statement specializes to the source
--   - reading: completeness c and soundness s of '(P', V') and (P, V)' → hypotheses on (P', V'), whose guarantees the compiler preserves; reason: 'it preserves the following guarantees from the original protocol (P', V')'
--   - reading: communication/computation × poly(λ), prover expected computation + poly(|x|, λ, 1/ε) → PPT verifier, uniform prover, and expected cost ≤ p(λ)·|P'| + p(λ + |x| + ⌈1/ε⌉) on repairable honest inputs; reason: explicit form of the two bounds
--   - reading: T = ⌈2^{λ/2}⌉ → a parameter of the construction, not of the statement; reason: it appears only inside Construction 6
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, pp. 83-84 (PDF 86-87), Theorem 19

import Mathlib
import Definitions.hex_e8.hex_02.Def_QCatCVQC_Repair_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Theorem 19** (arXiv:2602.09282v2, pp. 83–84, PDF 86–87). Let `L ∈ QMA_{a,b}` with verifier `V_QMA`,
`(P, V)` any CVQC w.r.t. `V_QMA` and `(P', V')` any CVQC which is `(1 − 2^{−λ})`-gentle with respect to
`(P, V)`. For `0 < ε = ε(λ, |x|) ≤ 1` with `(3/2)√(2δ) ≤ 2ε`, `δ = 2^{−λ}` (and `T = ⌈2^{λ/2}⌉`), the
compiler of Construction 6 converts `(P', V')` into a CVQC `(P'', V'')` for `L` with:
* quality preservation with loss `4ε`: a negligible `μ` such that for every `x ∈ L_yes` and every
  `ρ ∈ Repairable_{p,ε}(x)`, `p ≥ a + 4ε`, `Pr[ρ_h ∈ Repairable_{p−4ε,ε}(x)] ≥ 1 − μ(λ)`;
1. soundness `s + negl(λ)` (testable case: `(η, s + negl(λ))` with the same `η`);
2. completeness `c − negl(λ)` for the repairable witnesses above;
3. communication and computation grow by a factor `poly(λ)`, the prover's expected computation by an
   additive `poly(|x|, λ, 1/ε)`;
4. a `(d, s, δ)` (testable) argument of knowledge becomes `(d + 1, s + negl(λ), δ − negl(λ))`.

Formalized for the verifier of Construction 6 (`V'` followed by the release of the base coins) and
an honest prover for it; instances `|x| ≤ q(λ)`. -/
theorem theorem_19 (G : GateSet) (hG : QiOPoQ.Supplement.IsUniversal G) (L : PromiseLang)
    (Vq : QMAVerifier G) (a b : ℕ → ℝ) (hdec : Vq.Decides L a b) (q : Polynomial ℕ)
    (Pb Pc' : Protocol G) (hVb : VerifierPPT Pb.V) (hPb : ProverUniform Pb)
    (hinb : ∀ l x, Pb.inLen l x = Vq.wlen x.length ∧ Pb.wOff l x = 0)
    (hV' : VerifierPPT Pc'.V) (hP' : ProverUniform Pc')
    (hgentle : GentleWrt Pc' Pb (fun l n => n ≤ q.eval l) (fun l _ => 1 / 2 ^ l))
    (ε : ℕ → ℕ → ℝ) (hε : ∀ l n, 0 < ε l n ∧ ε l n ≤ 1 ∧ 3 / 2 * Real.sqrt (2 * (1 / 2 ^ l)) ≤ 2 * ε l n) :
    let V'' := c6Verifier Pc'.V (fun l n => (Pb.V.shape l n).coins)
    ∃ (P'' : (l : ℕ) → (x : Str) → Strategy G (V''.sh l x)) (inL wO : ℕ → Str → ℕ),
      let Pc'' : Protocol G := ⟨V'', P'', inL, wO⟩
      -- quality preservation with loss `4ε`
      (∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ l x, x ∈ L.yes → x.length ≤ q.eval l → ∀ p : ℝ, p ≤ 1 →
        a x.length + 4 * ε l x.length ≤ p → ∀ ρ, IsDensity ρ → Repairable Vq l x p (ε l x.length) ρ →
        1 - μ l ≤ probEv V'' l x (P'' l x) (Pc''.initMixed l x _ ρ) fun _ _ σ =>
          Repairable Vq l x (p - 4 * ε l x.length) (ε l x.length) (Pc''.residualW l x _ σ)) ∧
      -- 1. soundness
      (∀ s : ℕ → ℕ → ℝ, SoundNegl (G := G) Pc'.V L (fun l n => n ≤ q.eval l) s →
        SoundNegl (G := G) V'' L (fun l n => n ≤ q.eval l) s) ∧
      (∀ η s : ℕ → ℕ → ℝ, TestableSoundEv (G := G) Pc'.V L (fun l n => n ≤ q.eval l) η s →
        TestableSoundNegl (G := G) V'' L (fun l n => n ≤ q.eval l) η s) ∧
      -- 2. completeness for repairable witnesses
      (∀ c : ℕ → ℕ → ℝ, Complete Pc' Vq L a (fun l n => n ≤ q.eval l) c →
        ∃ ν : ℕ → ℝ, Negligible ν ∧ ∀ l x, x ∈ L.yes → x.length ≤ q.eval l → ∀ p : ℝ, p ≤ 1 →
          a x.length + 4 * ε l x.length ≤ p → ∀ ρ, IsDensity ρ → Repairable Vq l x p (ε l x.length) ρ →
          c l x.length - ν l ≤ accP V'' l x (P'' l x) (Pc''.initMixed l x _ ρ)) ∧
      -- 3. complexity
      VerifierPPT V'' ∧ ProverUniform Pc'' ∧
      (∃ pc : Polynomial ℕ, ∀ l x, x ∈ L.yes → x.length ≤ q.eval l → ∀ p : ℝ, p ≤ 1 →
        a x.length + 4 * ε l x.length ≤ p → ∀ ρ, IsDensity ρ → Repairable Vq l x p (ε l x.length) ρ →
        expCost V'' l x (P'' l x) (Pc''.initMixed l x _ ρ) ≤
          ((pc.eval l : ℕ) : ℝ) * (Pc'.P l x).size + ((pc.eval (l + x.length + ⌈1 / ε l x.length⌉₊) : ℕ) : ℝ)) ∧
      -- 4. testable argument of knowledge
      (∀ (Rl : Relation) (d : ℕ) (s δ : ℕ → ℕ → ℝ),
        IsTAoK (G := G) Pc'.V Rl L (fun l n => n ≤ q.eval l) d s δ →
        IsTAoKNegl (G := G) V'' Rl L (fun l n => n ≤ q.eval l) (d + 1) s δ) := by sorry

end QCatCVQC
