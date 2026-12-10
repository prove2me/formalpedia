-- Prove2me | Theorems.hex_f1.hex_69.Thm_Helfgott_cor_7_1_3_q_one_book
-- name    : Helfgott.cor_7_1_3_q_one_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T00:48:54.095616+00:00
-- url     : https://prove2.me/theorems/f169fe70-4b5a-51c7-a8b4-5dd5c8e926b7
-- title:
--   Corollary 7.1.3, modulus 1 case (zeta main term)
-- statement:
--   Let y >= 1e25, χ the primitive character modulo 1, and |δ| <= 4*300000 = 1200000. Then the twisted sum S_χ(δ/y) = Σ Λ(n)η(n/y)χ(n)e(nδ/y) differs from the zeta main term η̂(-δ)·y by at most (1e-17 + 4.7e6/√1/√y)·y. This is the q=1 case of Corollary 7.1.3 of Helfgott's book, i.e. the explicit formula for the summatory von Mangoldt function in its smoothed form; it is the substantive analytic input on the zeta side (H. L. Montgomery–R. C. Vaughan, explicit formula; cf. MinorArcs/Cor713.lean and PartIICited.lean of the repository). It is cited, not re-proved, in this project.
-- source:
--   Helfgott, The Ternary Goldbach Conjecture, Cor. 7.1.3 (q=1); repo calr3/ternary-goldbach PartIICited.lean

import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
open MeasureTheory FourierTransform
open scoped BigOperators Classical

namespace Helfgott

theorem cor_7_1_3_q_one_book {y : ℝ} (hy : (1e25 : ℝ) ≤ y) (χ : DirichletCharacter ℂ 1)
    (hχ : χ.IsPrimitive) {δ : ℝ} (hδ : |δ| ≤ (1200000 : ℝ)) :
    ‖Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * etaU (n / y) : ℝ) : ℂ)) ((δ / y : ℝ) : AddCircle (1 : ℝ)) -
        𝓕 (fun u => (etaU u : ℂ)) (-δ) * y‖ ≤
      (1e-17 + 4.7e6 / Real.sqrt 1 / Real.sqrt y) * y := by sorry

end Helfgott
