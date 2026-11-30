-- Prove2me | Theorems.hex_e9.hex_16.Thm_P2M_GlobalTheory_GenericOrder_mem_locP__295ad0aadec0
-- name    : P2M_GlobalTheory_GenericOrder_mem_locP__295ad0aadec0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:13:21.595933+00:00
-- url     : https://prove2.me/theorems/e91659c3-af86-5895-911a-3cf98b72b853
-- title:
--   P2 M Global Theory Generic Order mem loc P  295ad0aadec0: P2 M Global Theory Generic Order mem loc P  295ad0aadec0
-- statement:
--   The P2 M Global Theory Generic Order mem loc P  295ad0aadec0 construction uses the P2 M Global Theory Generic Order mem loc P  295ad0aadec0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLeOfSpan.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLeOfSpan.lean#L29-L30

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_b6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.GenericOrder

theorem P2M_GlobalTheory_GenericOrder_mem_locP__295ad0aadec0 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (p : Ideal R) [p.IsPrime]
    (L : Submodule R W) (x : W) : x ∈ Formalism.HermitianLatticesTheory.localization₂ p L ↔ ∃ s, s ∉ p ∧ s • x ∈ L := by sorry

alias «GlobalTheory».«GenericOrder».«mem_locP'» := P2M_GlobalTheory_GenericOrder_mem_locP__295ad0aadec0
