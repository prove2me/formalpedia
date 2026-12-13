-- Prove2me | Theorems.hex_fa.hex_c8.Thm_MindUploadingTheory_finite_uniform_time_perturbation
-- name    : MindUploadingTheory.finite_uniform_time_perturbation
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:08:06.907439+00:00
-- url     : https://prove2.me/theorems/fac87b29-1896-5625-abaf-b8875b003529
-- title:
--   Persistent local error has a bounded all-time and stationary effect
-- statement:
--   Uniform row error delta produces the geometric accumulated marginal-law error bound for every time. Any stationary probability law of Q is within delta/(1-rho) of the stationary law of P. This bounds marginals and stationary laws, not the full infinite trajectory law.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, selected explicit finite-model extension, 2026-12-02. https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The proposal specifies the exact hypotheses and does not claim to settle the broader biological question.

import Definitions.hex_ea.hex_a0.Def_MUT_LongRunLaws
open scoped BigOperators

namespace MindUploadingTheory

theorem finite_uniform_time_perturbation {X : Type} [Fintype X]
    (P Q : X → X → ℝ) (rho delta : ℝ) (hrho : 0 ≤ rho ∧ rho < 1)
    (hd : 0 ≤ delta) (hP : ∀ x, IsFiniteLaw (P x)) (hQ : ∀ x, IsFiniteLaw (Q x))
    (hrows : ∀ x y, finiteTV (P x) (P y) ≤ rho)
    (hlocal : ∀ x, finiteTV (P x) (Q x) ≤ delta)
    (mu nu : X → ℝ) (hmu : IsFiniteLaw mu) (hnu : IsFiniteLaw nu) :
    (∀ t : ℕ, finiteTV (iterateFiniteKernel P mu t) (iterateFiniteKernel Q nu t) ≤
      rho^t * finiteTV mu nu + delta * ∑ k ∈ Finset.range t, rho^k) ∧
    (∀ pi qi, IsFiniteStationary P pi → IsFiniteStationary Q qi →
      finiteTV pi qi ≤ delta / (1-rho)) := by sorry

end MindUploadingTheory
