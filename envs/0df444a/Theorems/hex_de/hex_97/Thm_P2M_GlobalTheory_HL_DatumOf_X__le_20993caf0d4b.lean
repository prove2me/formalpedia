-- Prove2me | Theorems.hex_de.hex_97.Thm_P2M_GlobalTheory_HL_DatumOf_X__le_20993caf0d4b
-- name    : P2M_GlobalTheory_HL_DatumOf_X__le_20993caf0d4b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:35:39.371305+00:00
-- url     : https://prove2.me/theorems/de9798a1-b17e-5895-84e3-ec3612299901
-- title:
--   P2 M Global Theory HL Datum Of X  le 20993caf0d4b: P2 M Global Theory HL Datum Of X  le 20993caf0d4b
-- statement:
--   The P2 M Global Theory HL Datum Of X  le 20993caf0d4b construction uses the P2 M Global Theory HL Datum Of X  le 20993caf0d4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianLatticeDatumEquivariantFlagIsometries.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianLatticeDatumEquivariantFlagIsometries.lean#L48-L51

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_7d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramesCommonStabiliserEqPairingMatrixStabiliser
import Definitions.hex_8f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemPerpSpan
import Definitions.hex_36.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDatumEquivariantFlagIsometries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.DatumOf
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable {L : LocE F E} {r k : ℕ} (S : Frames L r k)

theorem P2M_GlobalTheory_HL_DatumOf_X__le_20993caf0d4b : S.X' ≤ S.ME := by sorry

alias «GlobalTheory».«HL».«DatumOf».«X'_le» := P2M_GlobalTheory_HL_DatumOf_X__le_20993caf0d4b
