-- Prove2me | Theorems.hex_dd.hex_0c.Thm_MultidimBFM_theorem_4_7_v2_poly
-- name    : MultidimBFM.theorem_4_7_v2_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:23:51.20078+00:00
-- url     : https://prove2.me/theorems/dd0c548d-505d-5506-ab2b-7dcfe76b87dd
-- title:
--   Theorem 4.7 (polytime part): XOS-BFInExp runs in polynomial time given a demand oracle
-- statement:
--   This is the polynomial-time part of Theorem 4.7 of Neogi, Pashkovich and Swamy: Algorithm XOS-BFInExp with $\lambda = 1/2$, together with the Lemma 4.9 payments, can be run in polynomial time given a demand oracle for the XOS valuation $v$.
--
--   Claim: there are one oracle program $P$ and one polynomial $p$ such that, for every instance ($k \ge 1$ players owning groups of $n$ items, monotone normalized cost classes $C$, an XOS valuation $v \ge 0$, a rational budget $B > 0$) and every family of correct demand oracles for $v$, there is an optimal LP (1) selection rule and split-dependent payments $\mathrm{pay}(\omega, c, T)$ such that
--
--   1. the split lottery mechanism (uniform random split $\omega$, then $T \sim x^*$) is budget feasible in expectation,
--   2. its expected value is at least $\mathrm{OPT}_{\mathrm{Bench}}(v, B, c)/64$ for every report $c \in C$, and
--   3. on every rational report $c \in C$ of bit size $\sigma$, every run of $P$ with the oracle halts within $p(\sigma + |\text{input}|)$ steps, and its output $(\mathbf 1_T, \text{payments})$ has the law of the mechanism.
--
--   This is the second conjunct of `MultidimBFM.theorem_4_7_v2`.
--
--   **Formalization Note.** Identical to the second conjunct of `theorem_4_7_v2`; the machine, oracle ports and realization predicate `RealizesSplitLottery` are those of `Def_MultidimBFM_Oracles`, `Def_MultidimBFM_OracleMechs` and `Def_MultidimBFM_Section4_v2`.
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 4.7, p. 18, PDF 19 (second conjunct of MultidimBFM.theorem_4_7_v2)

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_79.hex_e1.Def_MultidimBFM_Section4_v2

namespace MultidimBFM

open SantaClausNSW.MaxMin

theorem theorem_4_7_v2_poly :
    ∃ P : Program, ∃ p : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℚ), 0 < B →
      ∀ (orc : Profile n k → Oracle), IsDemandOracleFamily owner C v orc →
      ∃ xsel : Split k → Profile n k → Finset (Fin n) → ℝ,
        IsBFInExpSel owner C v (B : ℝ) (1 / 2) xsel ∧
      ∃ pay : Split k → Profile n k → Finset (Fin n) → Fin k → ℝ,
        (SplitLotteryMech.mk (bfInExpCondProb owner v (B : ℝ) xsel) pay).IsBFInExpectation
          owner C (B : ℝ) ∧
        (∀ c, InClass C c →
          optBench owner v (B : ℝ) c / 64 ≤
            (SplitLotteryMech.mk (bfInExpCondProb owner v (B : ℝ) xsel) pay).expValue v c) ∧
        ∀ c, InClass C c → ∀ σ : ℕ, IsRatInstance σ v c →
          RealizesSplitLottery P (orc c) (mechInput owner σ B)
            (p.eval (instSize σ (mechInput owner σ B)))
            (SplitLotteryMech.mk (bfInExpCondProb owner v (B : ℝ) xsel) pay) c := by sorry

end MultidimBFM
