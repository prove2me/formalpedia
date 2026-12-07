-- Prove2me | Theorems.hex_fe.hex_bc.Thm_CTT_lambda_sub_turing
-- name    : CTT.lambda_sub_turing
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T17:14:28.514518+00:00
-- url     : https://prove2.me/theorems/febc3f04-de0c-5846-860f-ae878da509aa
-- title:
--   Milestone 4: every $\lambda$-definable partial function is Turing-computable
-- statement:
--   **Milestone 4.** For every $f : \mathbb{N} \rightharpoonup \mathbb{N}$: `CTT.LambdaComputable f → CTT.TuringComputable f`.
--
--   One direction of the goal theorem, isolated as an independent milestone: Church's $\lambda$-definable functions are all Turing-computable (Kleene 1936; Turing's 1937 correction to Church's 1936 paper). The classical proof implements $\lambda$-terms as string-manipulation procedures: encode terms as tape data, implement $\beta$-reduction by a machine (a diverging search for redexes when reduction does not reach a numeral), decode Church numerals, and lift the defining equivalence of `CTT.LambdaComputable` to the machine level. Unproved formalization target here (`sorry`); with Milestones 1 and 2 it assembles into the goal theorem.
-- source:
--   Classical (Kleene 1936; Turing 1937). A. M. Turing, "Computability and lambda-definability", Journal of Symbolic Logic 2 (1937), 153-163, https://doi.org/10.2307/2268811. A. M. Turing, "On computable numbers, with an application to the Entscheidungsproblem", Proceedings of the London Mathematical Society s2-42 (1936), 230-265, https://doi.org/10.1112/plms/s2-42.1.230.

import Mathlib
import Definitions.hex_09.hex_48.Def_CTT_Turing
import Definitions.hex_91.hex_71.Def_CTT_Lambda

namespace CTT

/-- Every lambda-definable partial function is Turing-computable. -/
theorem lambda_sub_turing :
    ∀ f : ℕ →. ℕ, LambdaComputable f → TuringComputable f := by
  sorry

end CTT
