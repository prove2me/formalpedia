-- Prove2me | Theorems.hex_ef.hex_7a.Thm_KeychainProblem_fact_3
-- name    : KeychainProblem.fact_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:57:41.084115+00:00
-- url     : https://prove2.me/theorems/ef7a5eff-a992-5cba-a8be-e47bbf4c6558
-- title:
--   Fact 3 — with many correct keys (even independent), exploitative policies can be suboptimal
-- statement:
--   There exist instances of the Keychain Problem with many correct keys, even with mutually independent acceptance events, in which exploitative policies are suboptimal. There are keychains $C_1,\dots,C_m\subseteq[n]$ and independent acceptance probabilities $q_k\in[0,1]$ such that some valid policy has strictly larger expected reward than every valid exploitative policy.
--
--   Differences from the source:
--   - reading: exploitative policies are suboptimal → every valid exploitative policy (Definition 1) has expected reward strictly below that of some valid policy; reason: the construction (pp. 30–32) beats every exploitative policy
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Fact 3, p. 30

import Mathlib
import Definitions.hex_12.hex_aa.Def_KeychainProblem_Policies
import Definitions.hex_46.hex_1b.Def_KeychainProblem_ManyKeys

namespace KeychainProblem

/-- **Fact 3** (Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem,
arXiv:2509.06187v2, Fact 3, p. 30; construction pp. 30–32). There exist instances of the Keychain
Problem with Many Correct Keys in which exploitative policies are suboptimal, even when the events
that each key opens the lock are mutually independent: there are keychains `C_1, …, C_m ⊆ [n]`
and independent acceptance probabilities `q_k ∈ [0, 1]` such that some valid policy has strictly
larger expected reward than every valid exploitative (Definition 1) policy.

**Formalization Note.** The prior of the correct-key set is the product of independent
Bernoulli(`q_k`) acceptance events (`indepProb`); policies are history-dependent and possibly
randomized; "identified" keys are those tested with positive feedback (Definition 1). -/
theorem fact_3 :
    ∃ (n : ℕ) (C : List (Finset (Fin n))) (q : Fin n → ℝ), (∀ k, 0 ≤ q k ∧ q k ≤ 1) ∧
      ∃ πs : KPolicy n, πs.Valid ∧
        ∀ π : KPolicy n, π.Valid → π.Exploitative →
          manyReward C q π < manyReward C q πs := by sorry

end KeychainProblem
