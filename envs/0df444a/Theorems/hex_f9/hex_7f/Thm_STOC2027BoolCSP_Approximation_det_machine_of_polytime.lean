-- Prove2me | Theorems.hex_f9.hex_7f.Thm_STOC2027BoolCSP_Approximation_det_machine_of_polytime
-- name    : STOC2027BoolCSP.Approximation.det_machine_of_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:43:06.492833+00:00
-- url     : https://prove2.me/theorems/f97f537e-b44b-5779-827a-25307c27d894
-- title:
--   Deterministic polynomial-time maps run on the coin machines of Theorem 1.1
-- statement:
--   Deterministic polynomial-time computations on bit strings are carried out by the randomized bit machines of Theorem 1.1, run without coins.
--
--   Let $F$ be a map from bit strings to bit strings that is computable in polynomial time by a multi-tape Turing machine over the binary alphabet. Then there are a randomized bit machine $M$ and a polynomial $p$ with natural coefficients such that, for every input word $w$,
--   $$M \text{ halts on input } w \text{ with the empty random tape within } p(|w|) \text{ steps, with output } F(w).$$
--
--   This is the bridge used for the deterministic components of the algorithm (the interior point of Lemma 7.1, the solver of (32) and the score factor of Lemma 7.2): each is shown to be a polynomial-time map between bit-string encodings, and this statement turns it into a machine of the model of Theorem 1.1.
--
--   **Formalization Note** Polynomial time is complexitylib's `Turing.MultiTapeTM.ComputableInPolyTime` with the identity encoding of bit strings; the machine model is `CoinMachine` with `HaltsWithin`.
-- source:
--   Approximation and Even Arity Hardness for Boolean Constraint Satisfaction (mission resource paper), Theorem 1.1 machine model and Section 7 (pp. 12-16); via the coin bridge of HypergraphUnreliability.FPRAS

import Mathlib
import Definitions.hex_65.hex_bf.Def_STOC2027BoolCSP_Approximation_Machine
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime

namespace STOC2027BoolCSP.Approximation

/-- A deterministic polynomial-time map on bit strings (multi-tape Turing machine, complexitylib)
is computed by one coin machine of this mission, run with the empty random tape, within a
polynomial number of steps in the input length. -/
theorem det_machine_of_polytime (F : List Bool → List Bool)
    (hF : Turing.MultiTapeTM.ComputableInPolyTime F (Function.Embedding.refl _)
      (Function.Embedding.refl _)) :
    ∃ (M : CoinMachine) (p : Polynomial ℕ), ∀ w : List Bool,
      M.HaltsWithin w [] (p.eval w.length) (F w) := by sorry

end STOC2027BoolCSP.Approximation
