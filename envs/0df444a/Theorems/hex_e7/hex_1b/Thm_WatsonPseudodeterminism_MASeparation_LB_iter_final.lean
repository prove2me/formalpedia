-- Prove2me | Theorems.hex_e7.hex_1b.Thm_WatsonPseudodeterminism_MASeparation_LB_iter_final
-- name    : WatsonPseudodeterminism.MASeparation.LB.iter_final
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:30:31.388687+00:00
-- url     : https://prove2.me/theorems/e71bc96e-4c08-562b-b036-7b67ec1ca91f
-- title:
--   The final contradiction of the §4 process
-- statement:
--   Under the hypotheses of the iteration, if moreover $F'$ is $0$ on all $0$-inputs of $F$, no state satisfying the invariant can have $|z_\leftarrow|\le n/6$: then $R_z$ consists of $0$-inputs, so a good protocol rejects almost all of $R_z$, contradicting the boosting step.
-- source:
--   Watson, Pseudodeterminism and MA != NP^BPP in Communication Complexity, STOC 2027 submission #13, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/13.pdf, §4, 'Contradiction' paragraph (p. 14)

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB

namespace WatsonPseudodeterminism.MASeparation.LB

open WatsonPseudodeterminism.MASeparation

/-- The final contradiction of §4: once |z_left| ≤ n/6 the slice R_z consists of
0-inputs, contradicting the boosting step. -/
theorem iter_final (r d : ℕ) (hr : 10 ^ 4 ≤ r) (hreven : Even r) (hd1 : 24 ≤ d) (hd2 : (d : ℝ) ≤ r / 100)
    (F' : BlockInput (gadgetLength (r * r)) (r * r) → BlockInput (gadgetLength (r * r)) (r * r) → Bool)
    (hsound : ∀ x y, liftedFn (r * r) x y = some false → F' x y = false)
    (hA : GoodApprox d F' (ValidSet (r * r)) 0.01)
    (t : ℕ) (z : Fin (r * r) → Bool) (s : GadgetStructure (gadgetLength (r * r)) (r * r))
    (R : GadgetRectangle (gadgetLength (r * r)) (r * r)) (k : ℝ)
    (hinv : IterInv r d F' t z s R k)
    (hleft : (leftWeight z : ℝ) ≤ ((r * r : ℕ) : ℝ) / 6) : False := by sorry

end WatsonPseudodeterminism.MASeparation.LB
