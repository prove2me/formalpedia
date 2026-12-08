-- Prove2me | Theorems.hex_f6.hex_e6.Thm_PerfCompQPS_theorem_1_1
-- name    : PerfCompQPS.theorem_1_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:35:18.870343+00:00
-- url     : https://prove2.me/theorems/f6e66e57-5951-5e7a-9cf3-b845bc0cc6f9
-- title:
--   Theorem 1.1: QIP(2) = QIP(2)₁ — two-message quantum interactive proofs achieve perfect completeness
-- statement:
--   For every admissible gate set $G$: $\mathrm{QIP}(2)[2/3,1/3]=\mathrm{QIP}(2)[1,1/3]$, that is $\mathrm{QIP}(2)=\mathrm{QIP}(2)_1$: every promise problem with a two-message quantum interactive proof system of completeness $2/3$ and soundness $1/3$ has one with perfect completeness and soundness $1/3$, and conversely.
--
--   Differences from the source:
--   - reading: QIP(2)_1 (subscript 1 = perfect completeness and (at most) constant soundness error, p. 2) → QIP2 G 1 (1/3), and QIP(2) = QIP2 G (2/3) (1/3); reason: p. 3 reduces the soundness s⋆ of the new system to 1/3 by [KW00, Theorem 6]; the explicit s⋆ is the milestone soundness_qip2
--   - reading: "any reasonable gateset" (p. 3) → every gate set G with IsAdmissibleGateSet G (H, X, CNOT exactly implementable; every gate's inverse and controlled version exactly implementable, with ancillas); reason: the paper does not define "reasonable"; these are the exact operations its constructions use (EPR pairs and projections, coherent copies, controlled V_j and V_j†); stated for every such G
--   - encoding: message and private registers whose sizes may change along the interaction (footnote 11); intermediate verifier measurements (Protocol 1, step 2.2) → one fixed-width register (M, W) padded with |0⟩ qubits; unitary verifier circuits and one final measurement of an output wire; reason: padding is the paper's own footnote 12, and deferring measurements to the end is standard; the classes and the acceptance probabilities are unchanged
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Theorem 1.1, p. 3

import Definitions.hex_81.hex_a8.Def_PerfCompQPS_Interactive
import Definitions.hex_df.hex_92.Def_PerfCompQPS_Constants

open Matrix

namespace PerfCompQPS

open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PolyTimeComputable)

/-- Theorem 1.1 (p. 3): `QIP(2) = QIP(2)₁`, read as `QIP(2)[2/3, 1/3] = QIP(2)[1, 1/3]`, for every
admissible gate set `G`. -/
theorem theorem_1_1 (G : GateSet) (hG : IsAdmissibleGateSet G) :
    QIP2 G (2 / 3) (1 / 3) = QIP2 G 1 (1 / 3) := by sorry

end PerfCompQPS
