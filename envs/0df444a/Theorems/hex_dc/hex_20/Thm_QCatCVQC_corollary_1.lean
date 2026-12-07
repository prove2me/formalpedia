-- Prove2me | Theorems.hex_dc.hex_20.Thm_QCatCVQC_corollary_1
-- name    : QCatCVQC.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:37.306619+00:00
-- url     : https://prove2.me/theorems/dc2034ba-a8b1-5346-b55d-e64710b17931
-- title:
--   Corollary 1 — witness-preserving CVQC
-- statement:
--   Let $\mathcal L\in\mathsf{QMA}_{a,b}$ with verifier $V_{\mathsf{QMA}}$. Assume a dual-mode trapdoor family with state recovery, a witness-preserving argument for NP, and a non-adaptive CVQC $(P,V)$ for $\mathcal L$ with completeness $1-\mathrm{negl}(\lambda)$ and a strict polynomial-time prover. Then the gentle compilation preserves any normalized joint input that the base honest protocol accepts with overwhelming probability, with the conditional joint residual-state guarantee of Definition 13; it satisfies Definition 13 when the base protocol has this acceptance guarantee for all inputs covered by that definition.
--
--   Formally: for every negligible $\mu$ there are negligible $\mu_2,\mu_3$ such that every joint input $|\tilde w\rangle$ accepted by the base honest protocol with probability $\ge1-\mu$ is left within $\mu_3$ except with probability $\mu_2$; and if high acceptance by $V_{\mathsf{QMA}}$ implies high acceptance by the base protocol, the compiled protocol is witness-preserving.
--
--   Differences from the source:
--   - reading: Construction 3 (its honest prover and verifier) → the verifier of Construction 3 exactly; existence of an efficient honest prover for it; reason: Construction 3's honest prover uses implementation subroutines (reversible circuits for PPT predicates, state preparations) fixed only up to approximation; the verifier, which carries soundness, is defined exactly
--   - reading: a dual-mode trapdoor family with state recovery and a witness-preserving argument for NP → F satisfies Definition 10; W R is a witness-preserving argument for every NP relation R with negligible preservation error and negligible soundness; reason: 'argument for NP' read as one argument for every NP language
--   - encoding: f_pp evaluated on the answer a_i → a_i padded with zeros to F's input length N(λ), assumed ≥ the base answer length; reason: X = {0,1}^N must contain the message; padding changes no message
--   - encoding: the base verifier's internal state st → st = the base coins r; reason: V_1 is a deterministic function of the coins, so the coins determine V_2(st, ·)
--   - encoding: QPT cheating provers, extractors and distinguishers (with quantum advice) → circuits over a fixed finite universal gate set G (containing I, X, CNOT, closed under adjoints); cheating provers are families of strategies indexed by (λ, x) of size polynomial in λ+|x|; reason: the standard non-uniform post-quantum model; for guarantees uniform over the allowed instances, indexing by x is equivalent to reading x
--   - encoding: QPT honest algorithms → hypothesis IsUniversal G on the gate set; reason: efficient honest provers are built over a universal gate set
--   - reading: instance quantifiers → instances with |x| ≤ q(λ) for a fixed polynomial q; reason: the convention of Section 3.4 (p. 17)
--   - reading: Definition 10's randomness domain R → membership r ∈ R (positive mass) is decidable in polynomial time (a clause of IsDMTF); reason: Construction 2's PPT verifier checks r_i, r_j ∈ R (p. 30) and the relation of L_NDCVQC (6) is an NP relation only if R is recognizable; Construction 1's R = Z_q^n × C is decidable in polynomial time
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 36 (PDF 39), Corollary 1

import Mathlib
import Definitions.hex_f1.hex_29.Def_QCatCVQC_Gentle_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Corollary 1 (Witness-Preserving CVQC)** (arXiv:2602.09282v2, p. 36, PDF 39). Let
`L ∈ QMA_{a,b}` with verifier `V_QMA`. Assume a dual-mode trapdoor function family with state recovery,
a witness-preserving argument for NP, and a non-adaptive CVQC `(P, V)` for `QMA_{a,b}` with completeness
`1 − negl(λ)` and a strict polynomial-time prover. Then the gentle compilation preserves any normalized
joint input that the base honest protocol accepts with overwhelming probability, with the conditional
joint residual-state guarantee of Definition 13; it satisfies Definition 13 when the base protocol has
this acceptance guarantee for all inputs covered by that definition. -/
theorem corollary_1 (G : GateSet) (hG : QiOPoQ.Supplement.IsUniversal G) (L : PromiseLang) (Vq : QMAVerifier G) (a b : ℕ → ℝ)
    (hdec : Vq.Decides L a b) (q : Polynomial ℕ)
    (F : DMTF G) (W : NPRel → Protocol G)
    (Pb : Protocol G) (hVb : VerifierPPT Pb.V) (hNA : NonAdaptive Pb.V) (hPb : ProverStrict Pb)
    (hin : ∀ l x, Pb.inLen l x = Vq.wlen x.length ∧ Pb.wOff l x = 0)
    (hFN : ∀ l n, n ≤ q.eval l → (Pb.V.shape l n).alen ≤ F.N l)
    (hF : F.IsDMTF)
    (hW : ∀ R : NPRel, R.IsNP → ∃ μ₁ μ₂ : ℕ → ℝ, Negligible μ₁ ∧ IsWPA (W R) R μ₁ μ₂ (fun _ _ => 0))
    (hcomp : ∃ ν : ℕ → ℝ, Negligible ν ∧ Complete Pb Vq L a (fun l n => n ≤ q.eval l) (fun l _ => 1 - ν l)) :
    let Rnd := ndRel Pb.V F (fun l _ => l)
    let V' := c3Verifier Pb.V F (fun l _ => l) (W Rnd).V
    ∃ P' : (l : ℕ) → (x : Str) → Strategy G (V'.sh l x),
      let Pc' := compiledProtocol Pb V' P'
      ProverStrict Pc' ∧
      (∀ μ : ℕ → ℝ, Negligible μ → ∃ μ₂ μ₃ : ℕ → ℝ, Negligible μ₂ ∧ Negligible μ₃ ∧
        ∀ l x, x.length ≤ q.eval l → ∀ (R : Type) [Fintype R] [DecidableEq R]
          (w : Bits (Vq.wlen x.length) × R → ℂ), IsUnitVec w →
          1 - μ l ≤ accP Pb.V l x (Pb.P l x) (Pb.initJoint l x _ w) →
          1 - μ₂ l ≤ probEv V' l x (P' l x) (Pc'.initJoint l x _ w)
            fun _ _ σ => traceDist (Pc'.residual l x _ σ) (proj w) ≤ μ₃ l) ∧
      ((∀ μ₁ : ℕ → ℝ, Negligible μ₁ → ∃ μ : ℕ → ℝ, Negligible μ ∧
          ∀ l x, x ∈ L.yes → x.length ≤ q.eval l → ∀ (R : Type) [Fintype R] [DecidableEq R]
            (w : Bits (Vq.wlen x.length) × R → ℂ), IsUnitVec w →
            1 - μ₁ l ≤ expect (Vq.M x ⊗ₖ (1 : Matrix R R ℂ)) w →
            1 - μ l ≤ accP Pb.V l x (Pb.P l x) (Pb.initJoint l x _ w)) →
        WitnessPreserving Pc' Vq L (fun l n => n ≤ q.eval l)) := by sorry

end QCatCVQC
