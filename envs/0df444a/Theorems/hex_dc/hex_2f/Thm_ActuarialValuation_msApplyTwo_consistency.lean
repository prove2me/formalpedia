-- Prove2me | Theorems.hex_dc.hex_2f.Thm_ActuarialValuation_msApplyTwo_consistency
-- name    : ActuarialValuation.msApplyTwo_consistency
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T13:56:32.397981+00:00
-- url     : https://prove2.me/theorems/dc2fd50f-369c-4f1f-b315-a2e5d3c0c0fb
-- title:
--   Finite-state transition and probability conservation: msApplyTwo_consistency
-- statement:
--   Chapman-Kolmogorov composition agrees with two successive population propagation steps. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   (pT)U=p(TU)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 305. S. David Promislow, Fundamentals of Actuarial Mathematics, third edition (2015), Chapter 19, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Dickson Hardy Waters (2009), Actuarial Mathematics for Life Contingent Risks, Chapter 8, https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/multiple-state-models/BFEB2CD04A3EA012FCB1C7E3A326E9A0; Buchardt, Møller and Schmidt, Cash flows and policyholder behaviour in the semi-Markov life insurance setup (2015), https://www.tandfonline.com/doi/full/10.1080/03461238.2013.879919. Parent topic: Finite discrete-time nonstationary and duration-dependent multi-state actuarial benefits, transition probabilities, reserve recursion, disability and surrender cashflows. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/multiple-state-models/BFEB2CD04A3EA012FCB1C7E3A326E9A0

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_4f.hex_17.Def_actuarial_msStep
import Definitions.hex_05.hex_92.Def_actuarial_msTwoStep
import Definitions.hex_1a.hex_57.Def_actuarial_msApplyTwo

namespace ActuarialValuation

theorem msApplyTwo_consistency (p : Fin 3 → ℝ) (T U : Fin 3 → Fin 3 → ℝ) (k : Fin 3) : msApplyTwo p T U k = msStep p (msTwoStep T U) k := by sorry

end ActuarialValuation
