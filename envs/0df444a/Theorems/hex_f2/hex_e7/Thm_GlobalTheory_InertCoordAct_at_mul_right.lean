-- Prove2me | Theorems.hex_f2.hex_e7.Thm_GlobalTheory_InertCoordAct_at_mul_right
-- name    : GlobalTheory.InertCoordAct.at_mul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:12:22.2715+00:00
-- url     : https://prove2.me/theorems/f2e7c663-faeb-578c-9444-f89b5a3ed83e
-- title:
--   Inert Coord Act: at mul right
-- statement:
--   The Inert Coord Act construction uses the at mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceActionOnTensorCoords.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceActionOnTensorCoords.lean#L12-L14

import Mathlib
import Definitions.hex_81.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InclRMulPtAt
import Definitions.hex_a8.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceActionOnTensorCoords
import Theorems.hex_95.hex_0a.Thm_GlobalTheory_VacAny_at_mul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc GlobalTheory.InertCoord
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.InertCoordAct

theorem GlobalTheory.InertCoordAct.at_mul_right {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {v : Pl F}
    (a : AE F E) {z : AE F E} (hz : At (evFin F v) z) : At (evFin F v) (z * a) := by sorry
