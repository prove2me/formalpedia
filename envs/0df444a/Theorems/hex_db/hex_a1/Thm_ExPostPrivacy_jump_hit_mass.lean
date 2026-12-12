-- Prove2me | Theorems.hex_db.hex_a1.Thm_ExPostPrivacy_jump_hit_mass
-- name    : ExPostPrivacy.jump_hit_mass
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:36:28.56012+00:00
-- url     : https://prove2.me/theorems/dba16459-d721-555e-9b30-58d6c20c0cea
-- title:
--   Fixed-candidate first-hit probabilities with a jump threshold
-- statement:
--   Freeze the entire candidate sequence. With a shared jump-process threshold and independent fresh Laplace tests, the first-hit probability at a specified index for the first input is at most exp(2Δ divided by the scale at that index) times the corresponding probability for the second input. The claim concerns finite first hits only.
-- source:
--   Conditional probability step in Whitehouse et al. https://arxiv.org/pdf/2206.07234 Theorem 5.1.

import Definitions.hex_43.hex_01.Def_ExPostPrivacy_Reduced

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem jump_hit_mass {X Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (adj : X → X → Prop) (G : Trials X Y) (hs : G.sensitive adj)
    (ν : Measure (ℕ → ℝ)) (hn : Fresh ν) :
    let P := (jumpLaw G.η G.U).prod ν
    ∀ x x', adj x x' → ∀ n w,
      ENNReal.ofReal (Real.exp (-G.price n w)) * P {z | (w,z) ∈ G.first x n} ≤
        P {z | (w,z) ∈ G.first x' n} := by sorry

end ExPostPrivacy
