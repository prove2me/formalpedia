-- Prove2me | Theorems.hex_e8.hex_c4.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_hermForm_smul_left
-- name    : ReciprocityTheory.MultiplicativeHeights.SemiPt.hermForm_smul_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T11:04:35.310142+00:00
-- url     : https://prove2.me/theorems/e8c4af4d-8f3b-4032-8db1-61b9cf8d2654
-- title:
--   Semi Pt: herm Form smul left
-- statement:
--   The Semi Pt construction uses the herm Form smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegZ.lean#L76-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegZ.lean#L76-L83

import Definitions.hex_0e.hex_e1.Def_ReciprocityTheory_SemistableReduction_SemiDegW
import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.SemiPt
open Matrix NumberField ComplexConjugate
open scoped ComplexOrder

theorem ReciprocityTheory.MultiplicativeHeights.SemiPt.hermForm_smul_left {K : Type} [Field K] [NumberField K] {r : ℕ} (S : HermForm K r)
    (t : K) (x y : Fin r → K) : S.h (t • x) y = S.c t * S.h x y := by sorry
