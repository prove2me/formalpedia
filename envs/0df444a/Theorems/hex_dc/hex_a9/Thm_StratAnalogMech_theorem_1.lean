-- Prove2me | Theorems.hex_dc.hex_a9.Thm_StratAnalogMech_theorem_1
-- name    : StratAnalogMech.theorem_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:20:32.947584+00:00
-- url     : https://prove2.me/theorems/dca944b1-05dd-58ea-a7db-efd295545047
-- title:
--   Theorem 1 — strategic equivalence transfers equilibria and their common knowledge
-- statement:
--   Let $X$ and $X'$ be strategically equivalent through $\alpha$, and let $F$ be a prior. (i) If $\sigma$ is a Bayes–Nash equilibrium of $X$ under $F$, then $\sigma'_i(t_i):=(\alpha_i)_\#\sigma_i(t_i)$ is a Bayes–Nash equilibrium of $X'$ under the same prior. (ii) If, in addition, it is common knowledge that $\sigma$ is an equilibrium of $X$ at $F$ (Definition 3) and it is common knowledge (Definition 6) that agents reason according to $\{(X,t_i,a)\Leftrightarrow_i(X',t_i,\alpha(a))\}$, then it is common knowledge that $\sigma'$ is an equilibrium of $X'$ at $F$; this holds for all families $(\mathfrak E_i)_i$ of possible entertainment sets.
--
--   Differences from the source:
--   - generalization: I finite and nonempty; outcome, type and action spaces standard Borel; utilities measurable (footnote 2) → I any finite type; arbitrary measurable spaces; each u_i(t_i, ·) measurable in the outcome; reason: the statement and its proof use only measurability in the outcome, and for I empty both sides hold trivially; every environment and mechanism of the paper is an instance, so the Lean statement specializes to the source
--   - reading: attention restricted to payoff situations and mixtures with finite expected utility (footnote 2) → FiniteEU (inner integral exists a.e., outer integrand integrable) is required of every payoff situation in comparisons, analogies, equilibria and dominance; deviations with infinite expected utility are not compared; reason: footnote 2 restricts the model to finite expected utilities; the Bochner integral's junk value 0 never enters a comparison
--   - reading: A_{-i}(σ,F|t_i), the conditional law of others' actions given t_i, used at every type t_i; τ#F the relabelled prior → a prior is a law with a fixed disintegration kernel per agent (Prior.IsValid); τ#F (Prior.push) pushes law and kernels forward; reason: the conditional law at every type needs a fixed version; the proof of Theorem 2 (p. 38) uses the pushed version 'by the definition of the pushforward prior τ#F'
--   - encoding: mixtures over an arbitrary probability space (S, μ) in Definition 4(ii) → S : Type with a σ-algebra, μ a probability measure, s ↦ A^s measurable into the Giry space, ∫_S A^s dμ = μ.bind A; reason: a mixture depends only on the image of μ on Δ(A) × Δ(A'), which lives on a Type-0 space; no instance is lost
--   - encoding: 'every two mechanisms' X = (A, Φ) of the environment → Mechanism E, a bundled structure with action types in Type and a Markov outcome kernel; reason: analogies and comparisons range over all mechanisms of the environment, which needs one type of mechanisms
--   - encoding: σ'_i(t_i) := (α_i)#σ_i(t_i); the analogy set {(X,t_i,a) ⇔_i (X',t_i,α(a))} → relabelStrategy α id σ and analogySet X X' α id; reason: the identity type relabelling; definitionally the printed objects
-- source:
--   Feffer and Tokarski, Strategically Analogous Mechanisms, arXiv:2605.12802v2, Theorem 1, p. 14

import Mathlib
import Definitions.hex_6b.hex_f5.Def_StratAnalogMech_Model
import Definitions.hex_97.hex_5f.Def_StratAnalogMech_Knowledge
import Definitions.hex_e2.hex_60.Def_StratAnalogMech_Relations

open MeasureTheory ProbabilityTheory

namespace StratAnalogMech

/-- **Theorem 1** (Feffer and Tokarski, Strategically Analogous Mechanisms, arXiv:2605.12802v2,
Theorem 1, p. 14). Let `X` and `X'` be strategically equivalent through `α`.
(i) If `σ` is an equilibrium of `X` for prior `F`, then `σ'_i(t_i) := (α_i)_#σ_i(t_i)` is an
equilibrium of `X'` for the same prior.
(ii) If, in addition, this equilibrium of `X` is commonly known and it is common knowledge that
agents reason according to `{(X, t_i, a) ⇔_i (X', t_i, α(a)) : i ∈ I, t_i ∈ T_i, a ∈ A}`, then the
equilibrium `σ'` of `X'` is commonly known.

**Formalization Note.** The analogy set of part (ii) is `analogySet X X' α id` and
`σ' = relabelStrategy α id σ` (the identity type relabelling). `F` is a prior with a fixed
disintegration (`Prior.IsValid`); both `σ` and `σ'` are evaluated with it. -/
theorem theorem_1 {I : Type} [Fintype I] [DecidableEq I] {Y : Type} [MeasurableSpace Y]
    {T : I → Type} [∀ i, MeasurableSpace (T i)] {E : Environment I Y T}
    (X X' : Mechanism E) (α : ∀ i, X.A i ≃ᵐ X'.A i) (hXX' : IsStratEquivalentVia X X' α)
    (F : Prior T) (hF : F.IsValid) (σ : Strategy X) :
    (IsBNE X F σ → IsBNE X' F (relabelStrategy α (fun i => MeasurableEquiv.refl (T i)) σ)) ∧
      ∀ 𝔈 : I → Set (Set (Awareness E)), IsEntertainmentFamilies 𝔈 →
        IsCKEquilibrium 𝔈 X F σ →
          IsCKReasoning 𝔈 (analogySet X X' α (fun i => MeasurableEquiv.refl (T i))) →
            IsCKEquilibrium 𝔈 X' F
              (relabelStrategy α (fun i => MeasurableEquiv.refl (T i)) σ) := by sorry

end StratAnalogMech
