-- Prove2me | Theorems.hex_ee.hex_cd.Thm_NearlyOptimalListLabeling_lemma13
-- name    : NearlyOptimalListLabeling.lemma13
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T22:01:08.879168+00:00
-- url     : https://prove2.me/theorems/eecdd8d7-7827-58c4-90c3-1576c56432fa
-- title:
--   Lemma 13 — probability of an expensive leaf
-- statement:
--   Fix a nonempty insertion prefix. The joint probability, over the algorithm and a uniformly random insertion in that prefix, of reaching a leaf whose initial occupancy exceeds $3/4$ is
--   $$
--   O(1/\log n).
--   $$
--
--   The constant is uniform over the initial keys and the fixed insertion prefix for the chosen tuning constants.
--
--   **Formalization note.** The joint law samples from any fixed nonempty prefix, with one constant uniform over legal inputs at sufficiently large size and sufficiently large $b$ with $a\ge100b$. The expensive tag uses strict occupancy $>3/4$ from §4, which implies the weak $1/4$ free-fraction bound used in §5.2.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, §5.2, pp. 14–16. https://arxiv.org/pdf/2405.00807v1#page=15

import Definitions.hex_d8.hex_c8.Def_NearlyOptimalListLabeling_History

namespace NearlyOptimalListLabeling

theorem lemma13 :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ≥ b₀, ∀ a ≥ 100 * b,
      ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
        let p : Tuning := ⟨m / 2, a, b⟩
        ∀ (leaf : LeafRule) (initial inserts : List ℕ)
          (hinput : Execution.AdmissibleInput m initial inserts) (hne : 0 < inserts.length),
          (PathSample.measure p leaf m initial inserts hne).real
            {sample | sample.endsExpensive} ≤ C / logSize (m / 2) := by sorry

end NearlyOptimalListLabeling
