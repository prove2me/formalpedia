-- Prove2me | Theorems.hex_f9.hex_ba.Thm_MinSharing_bounded_support_search
-- name    : MinSharing.bounded_support_search
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T01:07:19.921154+00:00
-- url     : https://prove2.me/theorems/f9bae9ab-0fcb-5c23-a131-f5adc6a967ff
-- title:
--   Bounded sharing search over fPO supports on the real RAM
-- statement:
--   Fix $n\ge 2$, a fairness notion $F$ (EF or PROP), and a natural number $b$. Call an fPO support eligible if it has at most $b$ sharings and contains the support of some feasible $F$-fair allocation. For any $m\ge1$ and real valuations, whenever an eligible support exists, a single real-RAM program outputs a feasible $F$-fair allocation supported inside an eligible support of minimum sharing count. With $h=n(n-1)/2$, its step bound is
--   $$K\,3^{h D_v}m^{h+2},$$
--   where the positive constant and the program may depend on $n,F,b$.
--
--   This isolates the search in the proof of Theorem 3.6(a). It generalizes the fixed cutoff $n-1$ to any fixed cutoff. The output may use a proper subset of the selected edges.
-- source:
--   Sandomirskiy and Segal-Halevi, Efficient Fair Division with Minimal Sharing, https://arxiv.org/pdf/1908.01669v3, p.14, proof of Theorem 3.6(a), steps 1–3 and running time, and p.19, §4.1. Auxiliary generalization to a fixed cutoff and support containment.

import Mathlib
import Definitions.hex_40.hex_a1.Def_SmaleNinth_RealRAM
import Definitions.hex_4e.hex_25.Def_MinSharing_Setting
import Definitions.hex_9a.hex_a9.Def_MinSharing_RAMInterface

set_option autoImplicit false

open CompetitiveChores.RichFamily SmaleNinth

namespace MinSharing

theorem bounded_support_search (n : ℕ) (hn : 2 ≤ n) (F : Fairness) (b : ℕ) :
    ∃ R : RAMProgram, ∃ K : ℝ, 0 < K ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ v : Fin n → Fin m → ℝ,
        (∃ y z, IsParetoOptimal v y ∧ numSharings y ≤ b ∧
          IsFeasible z ∧ IsFair F v z ∧ consumptionGraph z ⊆ consumptionGraph y) →
        HaltsWithOutputWithin n m R (instanceMem v)
          (K * (3 : ℝ) ^ (((n * (n - 1) / 2 : ℕ) : ℤ) * degeneracy v) *
            (m : ℝ) ^ (n * (n - 1) / 2 + 2))
          (fun z => IsFeasible z ∧ IsFair F v z ∧
            ∃ y, IsParetoOptimal v y ∧ numSharings y ≤ b ∧
              consumptionGraph z ⊆ consumptionGraph y ∧
              ∀ y' z', IsParetoOptimal v y' → numSharings y' ≤ b →
                IsFeasible z' → IsFair F v z' → consumptionGraph z' ⊆ consumptionGraph y' →
                numSharings y ≤ numSharings y') := by sorry

end MinSharing
