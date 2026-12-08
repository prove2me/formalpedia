-- Prove2me | Theorems.hex_e7.hex_1b.Thm_QRandSelfRed_corollary_B_2
-- name    : QRandSelfRed.corollary_B_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:12.233327+00:00
-- url     : https://prove2.me/theorems/e71b5b45-2348-55c3-9e56-7ee90a693116
-- title:
--   Corollary B.2 — a quantum algorithm correct on average with gate complexity T ≥ n becomes a worst-case algorithm with gate complexity Õ((q/ε)^{O(log 1/ε)}(T + nT^{1/3}))
-- statement:
--   There is a universal constant $C>0$ such that for every finite field $\mathbb F$ ($q=|\mathbb F|$), $n$ and $0<\varepsilon\le1/2$, every quantum algorithm $\mathcal A$ with coherent entry access to $M$ (one circuit with $U_M$ query gates only, input and output registers, measurements deferred) and every $T\ge n$ bounding its gate complexity (elementary gates plus $U_M$ queries), there is a randomized quantum algorithm $\mathcal B$ (obtained from $\mathcal A$, before $M$; same $U_M$ interface, $U_M$ queries only) such that for every $M$ with $\mathbb E_{z\sim\mathbb F^n}[\Pr[\mathcal A(z)=Mz]]\ge\varepsilon$, $\Pr[\mathcal B(x)=Mx]\ge2/3$ for every $x$, and every run of $\mathcal B$ has gate complexity at most $C\,(q/\varepsilon)^{C\log_2(1/\varepsilon)}(T+nT^{1/3})(\log_2(2+n+q+1/\varepsilon))^C$.
--
--   Differences from the source:
--   - reading: a quantum algorithm 𝒜 with coherent entry access and gate complexity T (internal randomness and measurements) → one unitary circuit with U_M query gates only (measurements deferred, randomness from gates), input z written in its input register; gate complexity = elementary gates + U_M queries ≤ T; reason: the proof begins by deferring 𝒜's measurements; each query is one gate as stated
--   - reading: there is a quantum algorithm ℬ (a fixed transformation of 𝒜) → for every 𝒜 there is ℬ, chosen before M, with 𝒜's U_M interface; reason: ∀𝒜 ∃ℬ ∀M is the same as a transformation fixed before M
--   - reading: every O(·), Õ(·) and the exponent O(log(1/ε)) → one universal constant C > 0 chosen before every parameter: Õ(f) ≤ C·f·(log₂(2 + X))^C with X the sum of the parameters whose logarithms are hidden, and (q/ε)^{O(log 1/ε)} ≤ (q/ε)^{C·log₂(1/ε)}; reason: Section 3 (p. 12): Õ hides polylogarithmic factors in n, q, 1/ε and the inverse error parameters; universal constants are the paper's convention
--   - reading: standard uniform quantum oracle circuit model with U_M, U_𝒪 (Section 3.4) → circuits of arbitrary one- and two-qubit unitaries and query gates on bit registers (field and index encodings chosen by the algorithm, identity on non-code strings), measurements deferred to the end, classical randomness as a uniform seed over finitely many circuits; time = elementary gates + U_M queries + T per U_𝒪 query; reason: the paper's model up to constant factors (deferred measurement); the field is a public parameter and a standard representation of it is part of the algorithm
--   - reading: a randomized *uniform* algorithm (a deterministic classical compiler outputs the circuit for each seed) → a family of randomized circuits for each choice of the public parameters (n, 𝔽, ε, b, κ, input x), chosen before M and 𝒪; computability of the compiler is not formalized; reason: the success and resource claims concern the circuits; quantifying them before the oracles keeps the oracle-independence the statement needs
--   - reading: resource bounds of the algorithm → bounds on every seed (worst case over the internal randomness); reason: the paper's algorithm has fixed worst-case bounds; this is at least as strong as an expected bound
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Corollary B.2, p. 40

import Definitions.hex_9a.hex_e4.Def_QRandSelfRed_Oracle

namespace QRandSelfRed

open Matrix

/-- **Corollary B.2 (Quantum algorithms for linear problems)** (arXiv:2609.39823v1,
Corollary B.2, p. 40). "Let `M ∈ 𝔽^{n×n}`, where `|𝔽| = q`, and let `0 < ε ≤ 1/2`. Assume
coherent entry access to `M`, with each query counted as one oracle gate. Suppose a quantum
algorithm `𝒜` has gate complexity `T ≥ n` and satisfies `E_{z∼𝔽^n}[Pr[𝒜(z) = Mz]] ≥ ε`, where
the inner probability is over the algorithm's internal randomness and quantum measurements.
Then there is a quantum algorithm `ℬ`, with coherent entry access to `M`, such that
`Pr[ℬ(x) = Mx] ≥ 2/3` for every `x ∈ 𝔽^n`, and whose gate complexity is
`Õ((q/ε)^{O(log(1/ε))}(T + nT^{1/3}))`."

`𝒜` is a circuit (measurements deferred) with `U_M` query gates only, input and output
registers, gate complexity `nElem + nM ≤ T`. With one universal `C`: for every field, `n`,
`0 < ε ≤ 1/2`, every such `𝒜` and every `T ≥ n` bounding its gate complexity there is a
randomized algorithm `ℬ` (chosen from `𝒜`, before `M`; same `U_M` interface, `U_M` queries
only) such that for every `M` with `E_z[Pr[𝒜(z) = Mz]] ≥ ε`, `Pr[ℬ(x) = Mx] ≥ 2/3` for every
`x`, and every run of `ℬ` has gate complexity
`≤ C (q/ε)^{C log₂(1/ε)} (T + nT^{1/3}) (log₂(2 + n + q + 1/ε))^C`. -/
theorem corollary_B_2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] (n : ℕ) (ε : ℝ),
        0 < ε → ε ≤ 1 / 2 →
        ∀ (𝒜 : QAlgM 𝔽 n) (T : ℕ), n ≤ T → 𝒜.circ.nO = 0 → 𝒜.circ.gates ≤ T →
          ∃ ℬ : LinAlg 𝔽 n, ℬ.L = 𝒜.L ∧
            (∀ M : Matrix (Fin n) (Fin n) 𝔽,
              (∑ z : Fin n → 𝔽, 𝒜.prob M z) / (Fintype.card (Fin n → 𝔽) : ℝ) ≥ ε →
                ∀ x : Fin n → 𝔽, ℬ.successProbM M x ≥ 2 / 3) ∧
            ∀ (x : Fin n → 𝔽) (σ : Fin ((ℬ.alg x).S + 1)),
              ((ℬ.alg x).circ σ).nO = 0 ∧
              ((((ℬ.alg x).circ σ).gates : ℕ) : ℝ) ≤
                C * qeFactor C (Fintype.card 𝔽) ε * ((T : ℝ) + n * (T : ℝ) ^ ((1 : ℝ) / 3)) *
                  polylog C ((n : ℝ) + Fintype.card 𝔽 + 1 / ε) := by sorry
