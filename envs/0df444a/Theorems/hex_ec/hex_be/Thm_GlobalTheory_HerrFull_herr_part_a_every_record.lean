-- Prove2me | Theorems.hex_ec.hex_be.Thm_GlobalTheory_HerrFull_herr_part_a_every_record
-- name    : GlobalTheory.HerrFull.herr_part_a_every_record
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:54:14.8496+00:00
-- url     : https://prove2.me/theorems/ecbef11e-038e-5b3a-81c9-ce9831742c11
-- title:
--   Herr Full: herr part a every record
-- statement:
--   The Herr Full construction uses the herr part a every record property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HerrPartAEveryRecord.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HerrPartAEveryRecord.lean#L8-L11

import Mathlib
import Definitions.hex_0e.hex_9f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapInjectiveBijectiveNorms
import Definitions.hex_4f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrAAndNatural
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrPartAEveryRecord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open GlobalTheory GlobalTheory.HerrFull

theorem GlobalTheory.HerrFull.herr_part_a_every_record :
    ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW),
      Formalism.MainNotions.LocalSituation.ClassMapInjectiveBijectiveNorms D HW F := by sorry
