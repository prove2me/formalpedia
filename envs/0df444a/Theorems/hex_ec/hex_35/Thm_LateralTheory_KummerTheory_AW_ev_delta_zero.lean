-- Prove2me | Theorems.hex_ec.hex_35.Thm_LateralTheory_KummerTheory_AW_ev_delta_zero
-- name    : LateralTheory.KummerTheory.AW.ev_delta_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:21:46.358374+00:00
-- url     : https://prove2.me/theorems/ec35b3ae-50a9-42ab-b015-7f6adb4b3b24
-- title:
--   AW: ev delta zero
-- statement:
--   The AW construction uses the ev delta zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCutEv.lean#L90-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCutEv.lean#L90-L95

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

theorem LateralTheory.KummerTheory.AW.ev_delta_zero {m : ℤ} (hm : n + 1 = m) (α : Cochain ((chains R).obj E) I n) (s t : ℤ) (hs : -((0 : ℕ) : ℤ) + n = s)
    (ht : -((0 : ℕ) : ℤ) + m = t) (U : Scheme.{0}) (x : Sx E 0 U) :
    ev (δ n m α) 0 t ht U x = Sec.map (I.d s t) (ev α 0 s hs U x) := by sorry
