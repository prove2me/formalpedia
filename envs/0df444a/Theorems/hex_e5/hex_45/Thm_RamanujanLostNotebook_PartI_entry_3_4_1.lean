-- Prove2me | Theorems.hex_e5.hex_45.Thm_RamanujanLostNotebook_PartI_entry_3_4_1
-- name    : RamanujanLostNotebook.PartI.entry_3_4_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:19:23.005745+00:00
-- url     : https://prove2.me/theorems/e5450940-2f5e-405c-9658-f01a542e97b4
-- title:
--   Cubic value at exp of minus pi sqrt ten
-- statement:
--   ch03Cubic(r) is the continued-fraction limit r/(1+(r³+r⁶)/(1+(r⁶+r¹²)/(1+…))); ch03CubicReal(q)=ch03Cubic(signed real cube root of q). This is a constant evaluation with no free parameters. Then ch03CubicReal (Real.exp (-Real.pi * Real.sqrt 10)) = (Real.sqrt (9 + 3 * Real.sqrt 6) - Real.sqrt (7 + 3 * Real.sqrt 6)) / ((1 + Real.sqrt 5) * Real.sqrt (Real.sqrt 6 + Real.sqrt 5)). The conclusion also asserts all displayed denominator nonvanishing and the required series, products and continued fractions converge.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.4.1, p. 105.

import Mathlib
import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_aa.hex_c2.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_cd.hex_87.Def_RamanujanLostNotebook_PartI_ch03_ch03SignedRoot

namespace RamanujanLostNotebook.PartI
theorem entry_3_4_1  :
    (ch03CubicConverges ((ch03SignedRoot (Real.exp ((-Real.pi) * (Real.sqrt 10)))) : ℂ)) ∧
    (((1 + (Real.sqrt 5)) * (Real.sqrt ((Real.sqrt 6) + (Real.sqrt 5)))) ≠ 0) ∧
    (ch03CubicReal (Real.exp (-Real.pi * Real.sqrt 10)) = (Real.sqrt (9 + 3 * Real.sqrt 6) - Real.sqrt (7 + 3 * Real.sqrt 6)) / ((1 + Real.sqrt 5) * Real.sqrt (Real.sqrt 6 + Real.sqrt 5))) := by sorry
end RamanujanLostNotebook.PartI
