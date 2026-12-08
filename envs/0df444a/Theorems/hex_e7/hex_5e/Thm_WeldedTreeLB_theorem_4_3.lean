-- Prove2me | Theorems.hex_e7.hex_5e.Thm_WeldedTreeLB_theorem_4_3
-- name    : WeldedTreeLB.theorem_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:25.62966+00:00
-- url     : https://prove2.me/theorems/e75e2a06-eab7-5a7c-b88b-8407959557bc
-- title:
--   Theorem 4.3 — path-finding lower bound: p_path ≤ O((n+2)⁴q⁶/N^{1/2}), so q = Ω(N^{1/12}/(n+2)^{2/3}) = 2^{Ω(n)}
-- statement:
--   Let $N=2^n$ with $n\ge2$ even, sample the independently matched welded tree ensemble $D$, and let an algorithm receive $P(\underline0_0)$ and make $q\ge1$ queries to the welded tree oracle; $p_{\mathrm{path}}$ is the probability that it outputs an ordered label sequence forming a path from $P(\underline0_0)$ to $P(\bar0_0)$, of any length. Let $S=(n+2)q$.
--
--   (a) (95) There is an absolute constant $C>0$ such that for all soundness and reachable-validity bounds $\varepsilon_{\mathrm{perm}},\nu_{\mathrm{perm}}$, every $Q\ge10(q+1)$ with $Q\le\min\{M,K_{\min}\}/2$ and every algorithm: $p_{\mathrm{path}}\le C(E_Q+V_Q)+C(\Delta_Q+qS^2/N^{1/4})^2$, with $E_Q=\varepsilon_{\mathrm{perm}}(Q,M)+\sum_c\varepsilon_{\mathrm{perm}}(Q,K_c)$, $V_Q=Q\sqrt{K/(M-Q)}+Q\sqrt{Q/(K_{\min}-Q)}$ and $\Delta_Q$ as in Lemma 4.2.
--
--   (b) (96) There is an absolute constant $C'>0$ such that for every even $n\ge2$, every $q\ge1$ and every algorithm, $p_{\mathrm{path}}\le C'(n+2)^4q^6/N^{1/2}$ (no hypothesis on $\varepsilon_{\mathrm{perm}}$, $\nu_{\mathrm{perm}}$).
--
--   (c) For every $p\in(0,1]$ there is $c>0$ such that $p_{\mathrm{path}}\ge p$ implies $q\ge c\,N^{1/12}/(n+2)^{2/3}$, and there are $c',\kappa>0$ such that $p_{\mathrm{path}}\ge p$ implies $q\ge c'\,2^{\kappa n}$ ($q=2^{\Omega(n)}$).
--
--   Differences from the source:
--   - encoding: n even (N = 2^n) → Even n ∧ 2 ≤ n; reason: at n = 0 each root is its own leaf, so leaf colors and the welds are undefined; every even n ≥ 2 is covered
--   - encoding: a quantum algorithm with arbitrary workspace and operations between queries → a unit initial state of the query registers and a finite workspace W, and unitaries U_0, …, U_q on all registers (oracle acting as O ⊗ I_W); reason: the standard purified query model; intermediate measurements are deferred
--   - encoding: the algorithm outputs a finite label sequence → the output is a decoding of a final computational-basis measurement of all registers into a list of labels; reason: any final measurement is a unitary (absorbed in U_q, with ancillas in W) followed by a basis measurement
--   - encoding: the algorithm receives the labels of specified vertices (p. 13) → the labels are written into s input label registers before U_0; reason: equivalent to any other way of handing the labels to the algorithm
--   - reading: ε_perm, "a uniform trace-distance soundness bound for q queries to a compressed permutation on a set of size L" (p. 9) → IsSoundnessBound eps: ½‖ρ^(perm) − ρ^(cpO)‖₁ ≤ eps q L for every L, encoding of [L], finite workspace, algorithm and q; reason: "uniform" read as uniform over algorithms, workspaces and encodings; the result is stated for every such eps
--   - reading: ν_perm, "a nondecreasing bound on ‖(1 − Π̄)|ψ⟩‖ for normalized states reached after at most r ordinary permutation queries, with the next query prepared" (p. 9) → IsReachValidityBound nu: monotone in r, and ‖ψ − Π̄ψ‖ ≤ nu r L for every state run U cpO (init ⊗ |∅⟩) j with j ≤ r, over any workspace and encoding; reason: literal reading; a circuit using another register for its permutation queries is equivalent after register swaps absorbed in the unitaries
--   - reading: the lesser color on "the lower child" (p. 11) → the lesser color on the child (2a+1)_{d+1}, the greater on (2a)_{d+1}; reason: a picture convention; the other choice is the image under a tree symmetry preserving the ensemble
--   - generalization: outputs "an ordered sequence of labels forming a path" from P(0̲_0) to P(0̄_0) → accepted outputs: first label P(0̲_0), last label P(0̄_0), consecutive labels joined by an edge of T_{P,W}; walks (repeated labels) are accepted; reason: a larger success event makes the upper bound stronger; the source proof erases loops first
--   - reading: "let Q = O(q + 1) be a sufficiently large bound on component queries" → every natural Q ≥ 10(q + 1); reason: "Q bounds the number of component permutation calls" read as Q at least the explicit call count of the paper's circuit (counted in Params); larger Q are allowed as in the source
--   - reading: "constant success probability requires q = Ω(N^{1/12}/(n + 2)^{2/3}) = 2^{Ω(n)}" → for every p ∈ (0, 1] there are c > 0 (and c', κ > 0) such that p_path ≥ p implies q ≥ c N^{1/12}/(n + 2)^{2/3} (and q ≥ c' 2^{κ n}); reason: the constants may depend on the success probability p, as in "constant success probability"; n, q and the algorithm are quantified after them
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Theorem 4.3, p. 25

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_48.hex_7b.Def_WeldedTreeLB_CompPerm
import Definitions.hex_80.hex_74.Def_WeldedTreeLB_Injective
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
import Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle
import Definitions.hex_7c.hex_02.Def_WeldedTreeLB_ColorWord
import Definitions.hex_0b.hex_55.Def_WeldedTreeLB_Params

namespace WeldedTreeLB

/-- **Theorem 4.3** (Path-finding lower bound; arXiv:2609.26712v1, Theorem 4.3, pp. 25–26,
eqs. (95), (96)). Let `N = 2^n` with `n ≥ 2` even, sample the independently matched welded tree
ensemble, and let an algorithm receive `P(0̲_0)` and make `q ≥ 1` queries; `p_path` is the
probability that it outputs an ordered label sequence forming a path from `P(0̲_0)` to `P(0̄_0)`
(any length). Let `S = (n + 2)q`.

(a) (95) There is an absolute constant `C` such that for all soundness and reachable-validity
bounds `ε_perm`, `ν_perm`, every `Q ≥ 10(q + 1)` (component call count of the algorithm and the
path verifier) with `Q ≤ min{M, K_min}/2`:
`p_path ≤ C (E_Q + V_Q) + C (Δ_Q + q S²/N^{1/4})²`.

(b) (96) There is an absolute constant `C'` with `p_path ≤ C' (n + 2)⁴ q⁶ / N^{1/2}`.

(c) For every `p ∈ (0, 1]` there is `c > 0` such that `p_path ≥ p` forces
`q ≥ c N^{1/12}/(n + 2)^{2/3}`; and there are `c', κ > 0` such that `p_path ≥ p` forces
`q ≥ c' 2^{κ n}` (`q = 2^{Ω(n)}`). -/
theorem theorem_4_3 :
    (∃ C : ℝ, 0 < C ∧
      ∀ (eps nu : ℕ → ℕ → ℝ), IsSoundnessBound eps → IsReachValidityBound nu →
      ∀ (n : ℕ), Even n → 2 ≤ n → ∀ (q Q : ℕ), 1 ≤ q → pathCalls q ≤ Q →
        (Q : ℝ) ≤ min (bigM n : ℝ) (Kmin n : ℝ) / 2 →
        ∀ (W : Type) [Fintype W] [DecidableEq W] (A : WAlg n 1 W), A.IsValid →
          pPath A q ≤ C * (EQ eps n Q + VQ n Q) +
            C * (DeltaQ nu n q Q + q * (((n + 2) * q : ℕ) : ℝ) ^ 2 / quarterN n) ^ 2) ∧
    (∃ C' : ℝ, 0 < C' ∧
      ∀ (n : ℕ), Even n → 2 ≤ n → ∀ q : ℕ, 1 ≤ q →
        ∀ (W : Type) [Fintype W] [DecidableEq W] (A : WAlg n 1 W), A.IsValid →
          pPath A q ≤ C' * ((n : ℝ) + 2) ^ 4 * (q : ℝ) ^ 6 / Real.sqrt ((2 : ℝ) ^ n)) ∧
    (∀ p : ℝ, 0 < p → p ≤ 1 →
      (∃ c : ℝ, 0 < c ∧
        ∀ (n : ℕ), Even n → 2 ≤ n → ∀ q : ℕ, 1 ≤ q →
          ∀ (W : Type) [Fintype W] [DecidableEq W] (A : WAlg n 1 W), A.IsValid →
            p ≤ pPath A q →
              c * ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 12) / ((n : ℝ) + 2) ^ ((2 : ℝ) / 3) ≤ q) ∧
      (∃ c' κ : ℝ, 0 < c' ∧ 0 < κ ∧
        ∀ (n : ℕ), Even n → 2 ≤ n → ∀ q : ℕ, 1 ≤ q →
          ∀ (W : Type) [Fintype W] [DecidableEq W] (A : WAlg n 1 W), A.IsValid →
            p ≤ pPath A q → c' * (2 : ℝ) ^ (κ * n) ≤ q)) := by sorry

end WeldedTreeLB
