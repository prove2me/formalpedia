-- Prove2me | Theorems.hex_e6.hex_8e.Thm_LateralTheory_KummerTheory_AW_val_succAbove
-- name    : LateralTheory.KummerTheory.AW.val_succAbove
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:15:45.305448+00:00
-- url     : https://prove2.me/theorems/e68e8504-c73f-53af-b65a-46ba784035c6
-- title:
--   AW: val succ Above
-- statement:
--   The AW construction uses the val succ Above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCutEv.lean#L116-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCutEv.lean#L116-L119

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AW
variable {R : Type} [CommRing R]
variable {E : Spc} {I : Cx R} {n : ℤ}

theorem LateralTheory.KummerTheory.AW.val_succAbove {N : ℕ} (i : Fin (N + 1)) (a : Fin N) :
    (i.succAbove a).val = if a.val < i.val then a.val else a.val + 1 := by sorry
