-- Prove2me | Theorems.hex_e0.hex_84.Thm_P2M_LateralTheory_KummerTheory_cast_zero__79b0b3fa5c95
-- name    : P2M_LateralTheory_KummerTheory_cast_zero__79b0b3fa5c95
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:14:00.074434+00:00
-- url     : https://prove2.me/theorems/e084f981-8b19-54e5-8adc-3dd57e3796e9
-- title:
--   P2 M Lateral Theory Kummer Theory cast zero  79b0b3fa5c95: P2 M Lateral Theory Kummer Theory cast zero  79b0b3fa5c95
-- statement:
--   The P2 M Lateral Theory Kummer Theory cast zero  79b0b3fa5c95 construction uses the P2 M Lateral Theory Kummer Theory cast zero  79b0b3fa5c95 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/StalkPf.lean#L73-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/StalkPf.lean#L73-L75

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_ea.hex_bf.Def_Development_EtaleCohomology_KummerTheory_StalkPf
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
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.KummerTheory

theorem P2M_LateralTheory_KummerTheory_cast_zero__79b0b3fa5c95 (q : ℕ) {E : Spc} {n i n' i' : ℤ} (h1 : n = n') (h2 : i = i') :
    (0 : Ht q E n i).cast h1 h2 = 0 := by sorry

alias «LateralTheory».«KummerTheory».«cast_zero'» := P2M_LateralTheory_KummerTheory_cast_zero__79b0b3fa5c95
