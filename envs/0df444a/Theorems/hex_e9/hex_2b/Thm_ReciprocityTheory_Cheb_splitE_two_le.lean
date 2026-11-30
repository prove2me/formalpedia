-- Prove2me | Theorems.hex_e9.hex_2b.Thm_ReciprocityTheory_Cheb_splitE_two_le
-- name    : ReciprocityTheory.Cheb.splitE_two_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T10:50:23.930971+00:00
-- url     : https://prove2.me/theorems/e92b56fd-fc35-5465-9f4b-8729130645e8
-- title:
--   Cheb: split E two le
-- statement:
--   The Cheb construction uses the split E two le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Chebotarev/SplitEA.lean#L58-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Chebotarev/SplitEA.lean#L58-L67

import Definitions.hex_b6.hex_0c.Def_ReciprocityTheory_Chebotarev_SplitA
import Definitions.hex_c1.hex_b9.Def_ReciprocityTheory_Chebotarev_SplitD
import Definitions.hex_39.hex_b4.Def_ReciprocityTheory_Chebotarev_SplitEA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open ReciprocityTheory ReciprocityTheory.Cheb
noncomputable section
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime]

theorem ReciprocityTheory.Cheb.splitE_two_le (hirr : Irreducible (Polynomial.cyclotomic l E)) (χ : DirichletCharacter ℂ l)
    (hχ : χ ≠ 1) : 2 ≤ Module.finrank E (IntermediateField.fixedField (splitEH hirr χ)) := by sorry
