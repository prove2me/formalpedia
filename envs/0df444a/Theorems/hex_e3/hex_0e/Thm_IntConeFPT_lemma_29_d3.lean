-- Prove2me | Theorems.hex_e3.hex_0e.Thm_IntConeFPT_lemma_29_d3
-- name    : IntConeFPT.lemma_29_d3
-- status  : Proved
-- author  : @ohnesorgefelix
-- created : 2026-11-30T10:17:06.952919+00:00
-- url     : https://prove2.me/theorems/e30edc53-c442-5a22-b0b4-4a3757914f12
-- title:
--   Lemma 29 (Integer Pricing) with running time $2^{O(d^3)}\cdot L^{O(1)}$
-- statement:
--   There are a constant $C$ and a deterministic algorithm that, given a valid instance, a type $t$, a residue $r\in\{0,\dots,2^d-1\}^d$ and $a\in\mathbb Q^{d+k}$, either reports $S^{(t)}_r=\emptyset$ (exactly when it is empty) or returns a rational generator $(x^\star,u^\star)\in V^{(t)}_r$ minimizing
--   $$
--   \min_{(x,u)\in S^{(t)}_r}\big(f^{(t)}(x)-\langle a,(x,u)\rangle\big)
--   $$
--   over all of $S^{(t)}_r$, whose encoding length is at most $|I|^C$, within $2^{C d^3}\cdot L^C$ steps, where $L$ is the length of the encoded input $(I,t,r,a)$.
--
--   This is Lemma 29 with the running time weakened from $2^{O(d^2\log(d+1))}\cdot L^{O(1)}$ to $2^{O(d^3)}\cdot L^{O(1)}$: the pricing step is carried out with an oracle Lenstra-type integer feasibility algorithm (Dadush; in the form of Koana–Kumabe, arXiv:2609.16923v2, Lemma 5, p.5), whose running time is $2^{O(n^3)}$ in the dimension, combined with bisection over the objective value and an exact LP for the final fiber vertex. The $d^3$ bound is still absorbed by the FPT bound of Theorem 1. This pricing step is the oracle behind Lemmas 5 and 12.
--
--   **Formalization Note** An algorithm is a Mathlib multi-stack Turing machine (`Turing.TM2ComputableAux`) over the alphabet $\{0,1,2,3\}$; numbers are written in binary (rationals in lowest terms) with the published encodings `encNat`, `encInt`, `encRat`, `encVec`, so the length of `encInstance I` is the paper's $|I|$ up to a constant factor. The constant $C$ is absolute and is chosen before the machine and before every input.
--
--   Differences from the source:
--   - weakening: running time $2^{O(d^2\log(d+1))}\cdot(|I|+\mathrm{enc}(a))^{O(1)}$ → $2^{C d^3}\cdot L^C$ (`oracleBound3`); reason: the integer step uses an oracle Lenstra algorithm with $2^{O(n^3)}$ running time; the bound remains single-exponential in a polynomial of $d$ and is absorbed by Theorem 1's FPT bound
--   - encoding: deterministic algorithm with running time in terms of the binary input length |I| (no machine model named) → a Mathlib TM2 machine (`Machine`) over the alphabet Fin 4, step count bounded via `RunsWithin` on the binary encodings; reason: |I| is the binary input length and every input is rational, so the standard deterministic Turing model applies; a polynomial RAM-to-TM overhead is absorbed into the O(·) exponents
--   - encoding: O(·) in the time bound (and |I|^{O(1)} encoding-length bounds) → one absolute constant C : ℕ quantified before the machine and all inputs; logarithms to base 2; reason: for d ≥ 1 every O(d), O(d² log(d+1)) and O(1) is at most C times the displayed expression; the log base changes only C
--   - encoding: the algorithm runs on instances of (♣) (rational polytopes, convex polynomial costs) → correctness and the step bound are required on valid instances only (`Instance.Valid`); behaviour on other inputs is unconstrained; reason: the paper specifies its algorithm only on such instances; this changes no instance the paper speaks about
--   - encoding: types t ∈ [τ] = {1, …, τ} → t : Fin τ (0-based); reason: Lean convention; same instances
--   - encoding: (B.1 fixes a type t) given r and a → input (I, t, r, a) encoded as encLocal I t r ++ encVec a_x ++ encVec a_u; reason: the type is part of the call; |I| + enc(a) is the input length up to separators
--   - encoding: r ∈ {0, …, 2^d − 1}^d → r : Fin d → Fin (2^d) (Residue d); reason: Lean convention; same residues
--   - reading: P^(1), …, P^(τ) (implicitly at least one type) → Instance.Valid requires 1 ≤ τ; reason: the paper lists τ types and its bounds contain log(τ + 1); there are no instances with τ = 0 in the source
-- source:
--   Jansen–Ohnesorge–Schumacher, A Constructive FPT Algorithm for Integer Cone Optimization with Convex Costs, arXiv:2609.31328 (preprint, sha256 9e28aed8…bc08a), Lemma 29, p.33 (Section B.1); running-time variant via Koana–Kumabe, arXiv:2609.16923v2, Lemma 5, p.5

import Mathlib
import Definitions.hex_10.hex_1d.Def_OnlineCRS_Combine_Sym
import Definitions.hex_a4.hex_d1.Def_OnlineCRS_Combine_encNat
import Definitions.hex_d9.hex_2f.Def_OnlineCRS_Combine_encInt
import Definitions.hex_76.hex_57.Def_OnlineCRS_Combine_encRat
import Definitions.hex_bd.hex_d4.Def_OnlineCRS_Combine_encVec
import Definitions.hex_7d.hex_b2.Def_IntConeFPT_Machine
import Definitions.hex_f1.hex_74.Def_IntConeFPT_oracleBound3
import Definitions.hex_46.hex_bc.Def_IntConeFPT_Instance
import Definitions.hex_13.hex_0a.Def_IntConeFPT_Problem
import Definitions.hex_29.hex_6f.Def_IntConeFPT_Residue
import Definitions.hex_f5.hex_46.Def_IntConeFPT_Formulation

open OnlineCRS.Combine

namespace IntConeFPT

theorem lemma_29_d3 :
    ∃ C : ℕ, ∃ M : Machine, ∀ I : Instance, I.Valid →
      ∀ (t : Fin I.τ) (r : Residue I.d) (ax : Fin I.d → ℚ) (au : Fin I.k → ℚ),
        let inp := encLocal I t r ++ encVec ax ++ encVec au
        ∃ o : Option ((Fin I.d → ℤ) × (Fin I.k → ℚ)),
          (o = none ↔ I.Sr t r = ∅) ∧
          (∀ g, o = some g →
            ratGen g.1 g.2 ∈ I.Vr t r ∧
            (∀ g' ∈ I.Sr t r,
              I.f t (fun i => (g.1 i : ℝ)) - pairing (ratPair ax au) (ratGen g.1 g.2).toReal ≤
                I.f t (fun i => (g'.1 i : ℝ)) - pairing (ratPair ax au) g'.toReal) ∧
            (encGen g.1 g.2).length ≤ (encInstance I).length ^ C) ∧
          RunsWithin M inp (encPricing o) (oracleBound3 C I.d inp.length) := by sorry

end IntConeFPT
