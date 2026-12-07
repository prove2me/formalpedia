-- Prove2me | Theorems.hex_e2.hex_4b.Thm_CTT_church_turing_thesis_lambda
-- name    : CTT.church_turing_thesis_lambda
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T17:09:56.720351+00:00
-- url     : https://prove2.me/theorems/e24be4af-1b05-57ee-aec5-b98e91bd9652
-- title:
--   Goal: the Church–Turing thesis for $\lambda$-definability
-- statement:
--   **The goal theorem of this mission.** `CTT.ChurchTuringThesis LambdaComputable`: a partial function $\mathbb{N} \rightharpoonup \mathbb{N}$ is $\lambda$-definable if and only if it is computable by a TM2 Turing machine in the sense of `CTT.TuringComputable`.
--
--   This realizes the thesis schema `CTT.ChurchTuringThesis` for a concrete, non-circular candidate $\mathrm{Eff}$ — one defined purely within the $\lambda$-calculus, with no reference to Turing machines — so the equivalence is a genuine mathematical claim about two independently-specified formal models, not a triviality.
--
--   Status, precisely: classically this is the combined content of Turing (1936), Kleene (1936) and Turing (1937), obtainable here by composing the two bridge theorems (`CTT.turing_iff_partrec`, `CTT.partrec_iff_lambda`); but no complete proof has been formalized in Mathlib or elsewhere to our knowledge, and the body below is `sorry` — a declared formalization target, not a proved result. This statement about two formal models must not be conflated with the informal Church–Turing thesis (the conceptual identification of effective computability with machine computability), which is not a theorem of any formal system.
-- source:
--   Classical equivalence (Turing 1936; Kleene 1936; Turing 1937) between two independent formal models, unformalized as a complete proof before. A. M. Turing, "On computable numbers, with an application to the Entscheidungsproblem", Proceedings of the London Mathematical Society s2-42 (1936), 230-265, https://doi.org/10.1112/plms/s2-42.1.230. S. C. Kleene, "General recursive functions of natural numbers", Mathematische Annalen 112 (1936), 727-742, https://doi.org/10.1007/BF01565439; and Introduction to Metamathematics, North-Holland, 1952. A. M. Turing, "Computability and lambda-definability", Journal of Symbolic Logic 2 (1937), 153-163, https://doi.org/10.2307/2268811.

import Mathlib
import Definitions.hex_09.hex_48.Def_CTT_Turing
import Definitions.hex_98.hex_c7.Def_CTT_Effective
import Definitions.hex_91.hex_71.Def_CTT_Lambda

namespace CTT

/-- The Church-Turing thesis realized for lambda-definability: a partial
function `ℕ →. ℕ` is lambda-definable if and only if it is computable by a
TM2 Turing machine in the sense of `CTT.TuringComputable`. -/
theorem church_turing_thesis_lambda : ChurchTuringThesis LambdaComputable := by
  sorry

end CTT
