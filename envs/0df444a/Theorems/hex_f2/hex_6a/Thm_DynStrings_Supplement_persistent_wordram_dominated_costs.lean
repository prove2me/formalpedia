-- Prove2me | Theorems.hex_f2.hex_6a.Thm_DynStrings_Supplement_persistent_wordram_dominated_costs
-- name    : DynStrings.Supplement.persistent_wordram_dominated_costs
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T21:04:42.507264+00:00
-- url     : https://prove2.me/theorems/f26a3eac-11e8-5cad-9c62-2caabffc69f7
-- title:
--   Persistent Word-RAM construction with dominated snapshot laws
-- statement:
--   Construct one family of Word-RAM programs for all word sizes and admissible sequences. The programs must be correct on every outcome, and the data structure declares a family of independent uniform static parse orders for comparison. At a fixed state, charge the resident words to a universal constant times one plus the collection space parameter plus an execution-specific grammar weight. At a fixed deletion, charge time and transient space to a constant multiple of the baseline and an execution-specific exclusive grammar weight, with conditional budget expressed by the failure event of probability at most $\eta/2$.
--
--   For each execution-specific weight $H$ with its ideal analogue $G$, the pushforward measures must satisfy
--   $$
--   \operatorname{Law}(H)\le 4\operatorname{Law}(G).
--   $$
--   Both weights are measurable. Non-deletion operations meet the time and transient-space scales of Theorem 6.1, including the deterministic retrieval and equality clauses. This domination condition permits bounded-width priority orders.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, §§7–11, adapted to bounded-width priorities in the published Word-RAM model. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf#page=29

import Definitions.hex_83.hex_91.Def_DynStrings_Supplement_DynOps
import Definitions.hex_b3.hex_15.Def_DynStrings_Novelty
open DynStrings DynStrings.Supplement MeasureTheory ProbabilityTheory

theorem DynStrings.Supplement.persistent_wordram_dominated_costs :
    ∃ D : DataStructure,
      (∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
        Admissible w σ → ∀ ω : Coins,
          (initState D junk ω).isSome ∧
          ∀ (s : ℕ) (o : Op), σ[s]? = some o →
            ∃ r, opResult D junk σ ω s = some r ∧ AnswerOK D σ r o) ∧
      IsRandomOrders coinLaw (fun k ω => D.orders ω k) ∧
      (∃ A : ℝ, 0 < A ∧
        ∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
          Admissible w σ → ∀ s ≤ σ.length,
            AEMeasurable (fun ω => resident D junk σ ω s) coinLaw ∧
            ∃ g : Coins → ENNReal,
              (AEMeasurable g coinLaw ∧ AEMeasurable (fun ω => (unionSize D σ s ω : ENNReal)) coinLaw ∧
                  coinLaw.map g ≤ (4 : ENNReal) • coinLaw.map (fun ω => (unionSize D σ s ω : ENNReal))) ∧
              ∀ ω, resident D junk σ ω s ≤
                ENNReal.ofReal A * (1 + ENNReal.ofReal (DColl (coll σ s)) + g ω)) ∧
      ∀ C : ℝ, 1 ≤ C → ∃ M : ℝ, 0 < M ∧
        ∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
          Admissible w σ → ∀ η : ℝ, (2 : ℝ) ^ (-((w : ℝ) ^ C)) ≤ η → η < 1 →
            ∀ (s : ℕ) (o : Op), σ[s]? = some o →
              ((∀ x, o = .delete x →
                ∃ g : Coins → ENNReal,
                  (AEMeasurable g coinLaw ∧ AEMeasurable (fun ω => (Grel (D.orders ω) (str σ x) (coll σ (s + 1)) : ENNReal)) coinLaw ∧
                  coinLaw.map g ≤ (4 : ENNReal) • coinLaw.map (fun ω => (Grel (D.orders ω) (str σ x) (coll σ (s + 1)) : ENNReal))) ∧
                  coinLaw {ω | ENNReal.ofReal (M * timeBound σ s η o) + ENNReal.ofReal M * g ω <
                    max (opTime D junk σ ω s) (opTransient D junk σ ω s)} ≤
                    ENNReal.ofReal (η / 2)) ∧
              ((∀ x, o ≠ .delete x) →
                coinLaw {ω | ENNReal.ofReal (M * timeBound σ s η o) <
                  max (opTime D junk σ ω s) (opTransient D junk σ ω s)} ≤ ENNReal.ofReal η) ∧
              (∀ x, o = .get x → ∀ ω,
                opTime D junk σ ω s ≤ ENNReal.ofReal (M * (1 + (str σ x).length)) ∧
                opTransient D junk σ ω s ≤ ENNReal.ofReal (M * lg (str σ x).length)) ∧
              (∀ x y, o = .equal x y → ∀ ω,
                opTime D junk σ ω s ≤ ENNReal.ofReal M ∧
                opTransient D junk σ ω s ≤ ENNReal.ofReal M)) := by sorry
