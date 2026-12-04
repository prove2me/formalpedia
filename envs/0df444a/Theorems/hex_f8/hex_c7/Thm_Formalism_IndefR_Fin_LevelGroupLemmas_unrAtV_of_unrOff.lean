-- Prove2me | Theorems.hex_f8.hex_c7.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_unrAtV_of_unrOff
-- name    : Formalism.IndefR.Fin.LevelGroupLemmas.unrAtV_of_unrOff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:36:55.231613+00:00
-- url     : https://prove2.me/theorems/f8c7c4cf-5555-56eb-b90e-c1fb61bdcc83
-- title:
--   Level Group Lemmas: unr At V of unr Off
-- statement:
--   The Level Group Lemmas construction uses the unr At V of unr Off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/AlgebraMapAEEqZero.lean#L86-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/AlgebraMapAEEqZero.lean#L86-L105

import Definitions.hex_23.hex_32.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SbHalfHalfInd
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Definitions.hex_03.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FstACoordOfInfPart
import Definitions.hex_d4.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSum
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Definitions.hex_d8.hex_14.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_AlgebraMapAEEqZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fin.LevelGroupLemmas.unrAtV_of_unrOff {e : AE D} {v : HeightOneSpectrum (𝓞 D.host.F)}
    (hv : (e + cA D e) * algebraMap (AF D.host.F) (AE D) (sA v 1) = 0) {χ : (AE D)ˣ →* Circle} (hU : UnrOff e χ) :
    WeilFull.UnrAtV (sA v 1) χ := by sorry
