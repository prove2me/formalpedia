-- Prove2me | Theorems.hex_df.hex_cb.Thm_ReciprocityTheory_MultiplicativeHeights_sdd_det_congr
-- name    : ReciprocityTheory.MultiplicativeHeights.sdd_det_congr
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:13:59.085261+00:00
-- url     : https://prove2.me/theorems/dfcbad5c-e7b2-4414-8c10-1dc8a65c7a65
-- title:
--   Multiplicative Heights: sdd det congr
-- statement:
--   The Multiplicative Heights construction uses the sdd det congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegDA.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegDA.lean#L87-L90

import Definitions.hex_cb.hex_a3.Def_ReciprocityTheory_SemistableReduction_SemiDegSt
import Definitions.hex_4d.hex_75.Def_ReciprocityTheory_SemistableReduction_SemiDegDA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open Matrix NumberField
open scoped ComplexOrder MatrixOrder

theorem ReciprocityTheory.MultiplicativeHeights.sdd_det_congr {n : ℕ} (B D : Matrix (Fin n) (Fin n) ℂ) :
    (Bᴴ * D * B).det = ((‖B.det‖ ^ 2 : ℝ) : ℂ) * D.det := by sorry
