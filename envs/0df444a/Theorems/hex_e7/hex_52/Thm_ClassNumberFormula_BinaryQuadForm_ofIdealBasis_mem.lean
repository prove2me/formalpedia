-- Prove2me | Theorems.hex_e7.hex_52.Thm_ClassNumberFormula_BinaryQuadForm_ofIdealBasis_mem
-- name    : ClassNumberFormula.BinaryQuadForm.ofIdealBasis_mem
-- status  : Disproved
-- author  : @pageman
-- created : 2026-11-30T14:52:05.359358+00:00
-- url     : https://prove2.me/theorems/e75246ea-ad54-53ab-a247-02821dbed0bf
-- title:
--   The form of an oriented ideal basis lies in the forms of discriminant $d$
-- statement:
--   The form attached to an oriented basis of a nonzero ideal has
--   discriminant $d = \mathrm{quadDisc}\, m$, and when $d < 0$ its leading
--   coefficient is positive (norms of nonzero elements are positive in the
--   imaginary case). So the construction lands in the type of forms counted by
--   the form class number.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.ofIdealBasis_mem (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
    {I : Ideal (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))} (hI : I ≠ 0) (e : Module.Basis (Fin 2) ℤ I)
    (he : BinaryQuadForm.OrientedBasis m b e) :
    (BinaryQuadForm.ofIdealBasis m e).disc = quadDisc m ∧
      (quadDisc m < 0 → 0 < (BinaryQuadForm.ofIdealBasis m e).a) := by sorry

end ClassNumberFormula
