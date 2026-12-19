-- Prove2me | Theorems.hex_dd.hex_e6.Thm_MultidimBFM_theorem_5_9
-- name    : MultidimBFM.theorem_5_9
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:41:06.093066+00:00
-- url     : https://prove2.me/theorems/dde69185-ab38-51e4-8136-1f7d651d78fe
-- title:
--   Theorem 5.9 — 2ndOpt-CDemd is universally BF, runs in polytime with a constrained demand oracle, value ≥ opt^(2)/(32γ) for superadditive costs (corrected: no output at Val ≤ 0)
-- statement:
--   For a nonnegative XOS valuation, monotone normalized cost classes, $B>0$, any $\gamma\ge1$, any $\gamma$-approximation rule for the $\mathrm{opt}_i$ and any answers for $M^{(1)}$, $M^{(2)}$: Mechanism 2ndOpt-CDemd is universally budget feasible, and if all cost functions are superadditive it obtains expected value at least $\mathrm{opt}^{(2)}/(32\gamma)$ on every $c\in C$.
--
--   **Polytime clause.** For every $\gamma>2$ (the paper's $\gamma=2+\varepsilon$, via §8.1) there are one oracle program $P$ and one polynomial $p$ such that for every instance with superadditive cost classes (rational $B>0$) and every local family of correct constrained-demand oracles, there are a $\gamma$-approximation rule for the $\mathrm{opt}_i$ and rules for $M^{(1)}$, $M^{(2)}$ (to which the mechanism clauses apply) such that $P$ runs 2ndOpt-CDemd with them: on every report $c\in C$ with rational data of bit length $\le\sigma$, every run halts within $p(\sigma+|\text{input}|)$ work and the output list has the mechanism's law over (split, $j$).
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k with 0 < k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: private cost c_i : 2^{G_i} → ℝ₊, monotone and normalized, from a public class C_i → c_i : Finset (Fin n) → ℝ with c_i(S) = c_i(S ∩ G_i), c_i(∅) = 0, monotone (IsCostFn / IsCostClass); reason: bijection with the paper’s cost functions on 2^{G_i}; nonnegativity follows from normalization and monotonicity
--   - encoding: XOS valuation v : 2^U → ℝ₊ (maximum of finitely many additive functions, coefficients of any sign), normalized → CompDesignBFM.IsXOS v together with IsValuation v (v(∅) = 0, v ≥ 0); reason: same class: the published definition is the maximum of a nonempty finite family of real additive clauses and bundles nothing else
--   - encoding: budget B (the algorithm divides by B) → 0 < B; reason: nondegeneracy: κ = λV₁/B is undefined at B = 0, and a negative budget admits no outcome
--   - encoding: opt′_i, a γ-approximation to opt_i → any rule apx i (c_i) with opt_i/γ ≤ opt′_i ≤ opt_i, reading only player i’s report, for any γ ≥ 1; reason: the subroutine is any γ-approximation algorithm run on player i’s report
--   - reading: argmax / argmin steps (ties unspecified) → every selection rule meeting the argmax / argmin specification, quantified universally; reason: a mechanism is a fixed function of the reports; the claim has to hold whichever optimizer the oracle returns
--   - correction: Val = max_{i ∈ N₁} opt′_i used as a divisor for every value → no output (and no payment) when Val ≤ 0; reason: the weights ⌈2n v_e/Val⌉ and M⁽¹⁾’s price Val/(2B) divide by Val; Val = 0 happens when N₁ = ∅; the value bound is proved on the event where the second-best player is in N₁, where Val ≥ opt^(2)/γ, so nothing is lost when opt^(2) > 0 (DISPROOF.md)
--   - encoding: opt^(2), the second-largest opt_i value → optSecond = max over pairs i ≠ j of min(opt_i, opt_j); 0 when k = 1; reason: equal to max_{i ≠ i*} opt_i for every maximizer i*; for k = 1 there is no second value and 0 makes the bound trivially true, as the paper notes (OPT_Bench = 0 there)
--   - reading: "is universally budget-feasible … and with superadditive cost functions, obtains expected value" → universal budget feasibility for every class of monotone normalized costs; the value bound for superadditive classes; reason: the sentence attaches "with superadditive cost functions" to the value bound only; the budget-feasibility proof (Theorem 5.10) does not use superadditivity
--   - encoding: runs in polytime (no machine model named) → one fixed program of the published oracle RAM SantaClausNSW.MaxMin.Program (exact rationals, bit-cost work, fair coins and exact sampling from an explicit rational distribution) and one fixed polynomial p, chosen before the instance; every run halts within p(σ + |input|) work (HaltsWithin), σ bounding the bit length of every v(S) and c_i(S); reason: the standard bit-cost RAM with an oracle, already used for Theorems 2.1 and 8.1; the mechanism draws its random choices with the machine’s coin and sample instructions
--   - encoding: real data v, c, B → in the polytime clause B ∈ ℚ, and the realization is required on every report c ∈ C all of whose values v(S), c_i(S) are rationals of bit length ≤ σ (for every such σ); the mechanism clauses stay over ℝ; reason: an algorithm’s input is finite; irrational reports cannot be input
--   - encoding: given a constrained demand oracle (in addition to a value oracle, p. 11) → IsCDemandOracleFamily: the ports of IsDemandOracleFamily plus port 3 (argmax of v − κc over {S ⊆ A : v(S) ≤ Val}); reason: a constrained demand oracle with a cap above every value is a demand oracle, so offering port 0 adds no power
--   - reading: a (constrained) demand oracle for the class C takes q ∈ C, κ ≥ 0 (and Val), A ⊆ U and returns an argmax over subsets of A (p. 11, PDF 12) → a family orc of oracles, one per reported profile, correct on every rational report in C, whose answer to a (constrained-)demand question over A depends only on the price function c(S), S ⊆ A (IsLocalOracleFamily); reason: p. 11 defines the oracle as a function of its input; without locality an oracle reached through one report could depend on other players’ reports, and the program would not run a fixed mechanism
--   - reading: γ = 2 + ε for any ε > 0 (opt′_i, resp. V₁, via §8.1) → the polytime clause holds for every real γ > 2; reason: p. 30: “We can achieve γ = (2 + ε), for any ε > 0, in polytime using a constrained demand oracle; see Section 8.1”
--   - reading: runs in polytime given a constrained demand oracle (no class stated in the sentence) → the polytime clause is stated for superadditive cost classes; reason: the mechanism’s input is “with superadditive costs” (p. 30, PDF 31) and its step 2 uses §8.1’s (2 + ε)-approximation, which needs superadditive costs; universal budget feasibility for every class stays in the first conjunct
--   - reading: the mechanism runs in polytime (its argmax steps return whatever the oracle / subroutine returns) → the program realizes the mechanism for some selection rules (and payments) meeting the theorem’s specifications: on every rational report the law of the output list (1_S followed by the k payments) equals the mechanism’s outcome law (Realizes / RealizesMix / RealizesLottery); reason: an implementation fixes the ties through its oracle answers; the mechanism clauses already hold for every rule, so the realized rule inherits them
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 5.9, p. 30, PDF 31

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs

namespace MultidimBFM

open SantaClausNSW.MaxMin

/-- **Theorem 5.9** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism
Design, arXiv:2508.09367v3, Theorem 5.9, p. 30, PDF 31). Mechanism 2ndOpt-CDemd is universally
budget-feasible, runs in polytime given a constrained demand oracle, and with superadditive cost
functions, obtains expected value at least `opt^(2)/(32γ)`, where `opt^(2)` is the second-largest
`opt_i` value.

First conjunct (mechanism clauses): for every `γ ≥ 1` and all rules, universal budget feasibility
for every class of monotone normalized costs, and the value bound for superadditive classes.
Second conjunct (polytime clause): for every `γ > 2` (the paper's `γ = 2 + ε`, step 2
via §8.1) there are one oracle program `P` and one polynomial `p` such that on every instance with
superadditive cost classes (the mechanism's input class), with any local family of correct
constrained-demand oracles, `P` runs 2ndOpt-CDemd for some `γ`-approximation rule of the `opt_i`
and some rules for `M⁽¹⁾`, `M⁽²⁾` (to which the first conjunct applies): on every rational report
`c ∈ C` every run halts within `p(σ + |input|)` work and the output (`1_S`, payments) has the law
of the mechanism under the uniform (split, `j`).

**Formalization Note.** XOS valuation `v ≥ 0`, monotone normalized cost classes, `B > 0`
(rational in the polytime clause). No output when `Val ≤ 0` (boundary convention). Machine and
oracles: `Def_MultidimBFM_Oracles`, `Def_MultidimBFM_OracleMechs`. -/
theorem theorem_5_9 :
    (∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℝ), 0 < B → ∀ (γ : ℝ), 1 ≤ γ →
      ∀ (apx : Fin k → CostFn n → ℝ), IsOptApprox owner C v B γ apx →
      ∀ (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n)), IsM1Sel owner C v B m1sel →
      ∀ (m2sel : Fin k → ℝ → CostFn n → Fin n), IsM2Sel owner C v m2sel →
      (FinMixMech.mk halfSplitProb (cdemdMech owner v B apx m1sel m2sel)).IsUniversallyBF owner C B ∧
        ((∀ i, ∀ ci ∈ C i, IsSuperadditive ci) → ∀ c, InClass C c →
          optSecond owner v B c / (32 * γ) ≤
            (FinMixMech.mk halfSplitProb (cdemdMech owner v B apx m1sel m2sel)).expValue v c)) ∧
    (∀ γ : ℝ, 2 < γ → ∃ P : Program, ∃ p : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → (∀ i, ∀ ci ∈ C i, IsSuperadditive ci) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℚ), 0 < B →
      ∀ (orc : Profile n k → Oracle), IsCDemandOracleFamily owner C v orc →
      ∃ apx : Fin k → CostFn n → ℝ, IsOptApprox owner C v (B : ℝ) γ apx ∧
      ∃ m1sel : Fin k → ℝ → CostFn n → Finset (Fin n), IsM1Sel owner C v (B : ℝ) m1sel ∧
      ∃ m2sel : Fin k → ℝ → CostFn n → Fin n, IsM2Sel owner C v m2sel ∧
        ∀ c, InClass C c → ∀ σ : ℕ, IsRatInstance σ v c →
          RealizesMix P (orc c) (mechInput owner σ B) (p.eval (instSize σ (mechInput owner σ B)))
            (FinMixMech.mk halfSplitProb (cdemdMech owner v (B : ℝ) apx m1sel m2sel)) c) := by sorry

end MultidimBFM
