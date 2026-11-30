-- Prove2me | Theorems.hex_f9.hex_e7.Thm_ColomboGeneralK2_Odd_exists_perm_smul_mem_orderedChamber
-- name    : ColomboGeneralK2.Odd.exists_perm_smul_mem_orderedChamber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:35:12.807825+00:00
-- url     : https://prove2.me/theorems/f9e729ab-bff2-51cd-884d-3a46da9ed74e
-- title:
--   Odd: exists perm smul mem ordered Chamber
-- statement:
--   Any injective tuple can be moved into the strict ordered chamber.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L105-L112
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L105-L112

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section

theorem ColomboGeneralK2.Odd.exists_perm_smul_mem_orderedChamber {m : Nat}
    (t : Fin m → Real) (ht : Function.Injective t) :
    ∃ σ : Equiv.Perm (Fin m), σ • t ∈ orderedChamber m := by sorry
