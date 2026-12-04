-- Prove2me | Theorems.hex_fc.hex_b6.Thm_ClassNumberFormula_BinaryQuadForm_properlyEquivalent_of_mk0_eq_neg
-- name    : ClassNumberFormula.BinaryQuadForm.properlyEquivalent_of_mk0_eq_neg
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:53:34.659101+00:00
-- url     : https://prove2.me/theorems/fcb6cbd8-6835-5676-bb11-8af0b0e12ab6
-- title:
--   Equal ideal classes give properly equivalent forms (negative discriminant)
-- statement:
--   For d < 0 fundamental, forms of discriminant d with positive a whose attached ideals lie in the same ideal class are properly equivalent. The nonvanishing of the attached ideals is taken as a hypothesis (it is formIdeal_ne_zero in the tree).
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.properlyEquivalent_of_mk0_eq_neg (d : ℤ) (hd : d < 0)
    (m : ℤ) (hm : Squarefree m) (hm0 : m ≠ 0) (hm1 : m ≠ 1) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (hdisc : quadDisc m = d)
    (f g : BinaryQuadForm) (hf : f.disc = d) (hg : g.disc = d)
    (ha : 0 < f.a) (hb : 0 < g.a)
    (hfnz : f.formIdeal m (hdisc ▸ hf) ≠ 0) (hgnz : g.formIdeal m (hdisc ▸ hg) ≠ 0)
    (h : ClassGroup.mk0 ⟨g.formIdeal m (hdisc ▸ hg), mem_nonZeroDivisors_iff_ne_zero.mpr hgnz⟩ =
         ClassGroup.mk0 ⟨f.formIdeal m (hdisc ▸ hf), mem_nonZeroDivisors_iff_ne_zero.mpr hfnz⟩) :
    BinaryQuadForm.ProperlyEquivalent f g := by sorry

end ClassNumberFormula
