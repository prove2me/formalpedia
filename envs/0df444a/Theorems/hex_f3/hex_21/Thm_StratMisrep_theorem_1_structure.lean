-- Prove2me | Theorems.hex_f3.hex_21.Thm_StratMisrep_theorem_1_structure
-- name    : StratMisrep.theorem_1_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:02:46.721819+00:00
-- url     : https://prove2.me/theorems/f321aa7e-de85-536b-b22b-7c1d9971da9a
-- title:
--   Theorem 1 (structure): optimal contests partition $\Theta$ into no-tension, no-effort and efficient regions
-- statement:
--   **Region structure of every optimal contest** (arXiv:2603.04173v1, Theorem 1, p. 11, structural part; proof in Section A.4, pp. 27–31; corrected as in the formalization of Theorem 1).
--
--   Let $(Q,U)$ be an optimal solution of $(\hat P_\alpha)$ for $n>k\ge1$ agents and items, $\eta>0$ and $\alpha\in(0,1)$. Then there is a countable family $\mathcal I$ of pairwise disjoint non-empty open intervals $(a,b)\subseteq\Theta=[\underline\theta,\bar\theta]$ with the following properties.
--
--   1. Each interval of $\mathcal I$ belongs to exactly one of three regions: the no-tension region ($Q=U=Q_E$ and $U'<\eta$), the no-effort region ($Q=U$, $U'=\eta$ and $\int_a^b Q\,dF=\int_a^b Q_E\,dF$), or the efficient region ($Q=Q_E>U$ and $U'=\eta$).
--   2. Every type $\theta\in\Theta$ either lies in an interval of $\mathcal I$, or is an endpoint of one, or satisfies $Q(\theta)=U(\theta)=Q_E(\theta)$ and lies in no open interval $(a,b)\subseteq\Theta$ belonging to one of the three regions.
--
--   Together with the existence of an optimal contest, this is Theorem 1.
--
--   **Formalization Note** $U'$ is the right derivative. The intervals are encoded as pairs $(a,b)$ of reals. The third alternative of item 2 corrects the printed statement, which is false as printed (see the formalization note of `StratMisrep.theorem_1`).
-- source:
--   Li--Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Theorem 1 (p. 11), proof Section A.4 (pp. 27-31)

import Mathlib
import Definitions.hex_a8.hex_04.Def_StratMisrep_Program
import Definitions.hex_7d.hex_48.Def_StratMisrep_Regions

namespace StratMisrep
theorem theorem_1_structure (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ) (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Q U : ℝ → ℝ) (hopt : IsOptimal D η α n k Q U) :
    ∃ I : Set (ℝ × ℝ), I.Countable ∧
      (∀ p ∈ I, D.lo ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ D.hi) ∧
      (∀ p ∈ I, ∀ p' ∈ I, p ≠ p' → Disjoint (Set.Ioo p.1 p.2) (Set.Ioo p'.1 p'.2)) ∧
      (∀ p ∈ I, ExactlyOneRegion D η n k Q U p.1 p.2) ∧
      ∀ θ ∈ Set.Icc D.lo D.hi,
        (∃ p ∈ I, θ ∈ Set.Ioo p.1 p.2) ∨ (∃ p ∈ I, θ = p.1 ∨ θ = p.2) ∨
          (Q θ = U θ ∧ U θ = QE D n k θ ∧
            ¬ ∃ a b : ℝ, D.lo ≤ a ∧ a < θ ∧ θ < b ∧ b ≤ D.hi ∧
              (NoTension D η n k Q U a b ∨ NoEffort D η n k Q U a b ∨
                Efficient D η n k Q U a b)) := by sorry
end StratMisrep
