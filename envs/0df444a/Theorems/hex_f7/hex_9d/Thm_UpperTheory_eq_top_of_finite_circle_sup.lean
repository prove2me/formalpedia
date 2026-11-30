-- Prove2me | Theorems.hex_f7.hex_9d.Thm_UpperTheory_eq_top_of_finite_circle_sup
-- name    : UpperTheory.eq_top_of_finite_circle_sup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:31:00.209265+00:00
-- url     : https://prove2.me/theorems/f79d55c2-1763-573c-841b-17a4aa4a1c9d
-- title:
--   Upper Theory: eq top of finite circle sup
-- statement:
--   The Upper Theory construction uses the eq top of finite circle sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/EqTopOfFiniteCircleSup.lean#L6-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/EqTopOfFiniteCircleSup.lean#L6-L30

import Mathlib
import Definitions.hex_ee.hex_c1.Def_Development_AutomorphicArithmetic_DivisorFrames_ClosedSubgroupEqTopOfDense
import Definitions.hex_b6.hex_f9.Def_Development_AutomorphicArithmetic_DivisorFrames_EqTopOfCircleSup
import Definitions.hex_30.hex_52.Def_Development_AutomorphicArithmetic_DivisorFrames_EqTopOfFiniteCircleSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology

theorem UpperTheory.eq_top_of_finite_circle_sup :
    ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] (M : Subgroup G), IsClosed (M : Set G) →
        (∀ μ : G →* Circle, Continuous μ → (∀ m ∈ M, μ m = 1) → μ = 1) →
        ∀ (ι : Type) (s : Finset ι) (c : ι → (Circle →* G)), (∀ i, Continuous (c i)) →
        (∀ W ∈ nhds (1 : G), ∃ O : OpenSubgroup G, ∀ o ∈ O, ∃ m ∈ M ⊔ ⨆ i ∈ s, (c i).range, ∃ w ∈ W, o = m * w) → M = ⊤ := by sorry
