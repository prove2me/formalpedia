-- Prove2me | Theorems.hex_fb.hex_c9.Thm_GaussFlowTest_lemma_E_12
-- name    : GaussFlowTest.lemma_E_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:26:06.64849+00:00
-- url     : https://prove2.me/theorems/fbc95773-f5d3-52cf-8f47-78c4790788bb
-- title:
--   Lemma E.12 — $\operatorname{spec}((P_{1,2}+P_{1,3}+P_{2,3})/3)\subseteq\{1\}\cup[0,5/9]$ for the pairwise SU(2) subgroups of SU(3)
-- statement:
--   In every finite-dimensional continuous unitary representation of $SU(3)$, let $P_{a,b}$ project onto the vectors unchanged by the $SU(2)$ subgroup mixing the coordinates $a,b$. Then $\operatorname{spec}((P_{1,2}+P_{1,3}+P_{2,3})/3)\subseteq\{1\}\cup[0,5/9]$ (E.85).
--
--   Differences from the source:
--   - encoding: the pairwise $SU(2)$ subgroup on coordinates $a,b$ → the elements of $SU(3)$ fixing the third basis vector (`pairSU2`, 0-based coordinates); reason: same subgroup
-- source:
--   arXiv:2609.40270v1, Lemma E.12, p. 57

import Definitions.hex_bf.hex_e5.Def_GaussFlowTest_Rep
import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Lemma E.12** (spectral bound for pairwise rotations in SU(3)), arXiv:2609.40270v1, p. 57.
In every finite-dimensional continuous unitary representation of SU(3), with `P_{a,b}` the projector
onto the vectors unchanged by the SU(2) subgroup acting on the coordinates `a, b`:
`spec((P_{1,2} + P_{1,3} + P_{2,3})/3) ⊆ {1} ∪ [0, 5/9]` (E.85). Coordinates are 0-based. -/
theorem lemma_E_12 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] (ρ : SU3 →* (E →L[ℂ] E)) (hρ : IsContUnitaryRep ρ) :
    SpecGap ((1 / 3 : ℂ) • (projOnto (fixedSpace ρ (pairSU2 0 1)) +
      projOnto (fixedSpace ρ (pairSU2 0 2)) + projOnto (fixedSpace ρ (pairSU2 1 2)))) (5 / 9) := by sorry

end GaussFlowTest
