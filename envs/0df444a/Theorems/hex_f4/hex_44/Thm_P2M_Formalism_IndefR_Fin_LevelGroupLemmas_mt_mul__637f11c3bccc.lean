-- Prove2me | Theorems.hex_f4.hex_44.Thm_P2M_Formalism_IndefR_Fin_LevelGroupLemmas_mt_mul__637f11c3bccc
-- name    : P2M_Formalism_IndefR_Fin_LevelGroupLemmas_mt_mul__637f11c3bccc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:58:45.996659+00:00
-- url     : https://prove2.me/theorems/f444665a-2529-586b-be90-7f8aa0ddc1ee
-- title:
--   P2 M Formalism Indef R Fin Level Group Lemmas mt mul  637f11c3bccc: P2 M Formalism Indef R Fin Level Group Lemmas mt mul  637f11c3bccc
-- statement:
--   The P2 M Formalism Indef R Fin Level Group Lemmas mt mul  637f11c3bccc construction uses the P2 M Formalism Indef R Fin Level Group Lemmas mt mul  637f11c3bccc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ActsLinOfSplitLin.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ActsLinOfSplitLin.lean#L14-L15

import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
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
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_IndefR_Fin_LevelGroupLemmas_mt_mul__637f11c3bccc (V : HSp D) (a b : GA D V) : Formalism.L2.Theta.mt V (a * b) = Formalism.L2.Theta.mt V a * Formalism.L2.Theta.mt V b := by sorry

alias «Formalism».«IndefR».«Fin».«LevelGroupLemmas».«mt_mul'» := P2M_Formalism_IndefR_Fin_LevelGroupLemmas_mt_mul__637f11c3bccc
