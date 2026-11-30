-- Prove2me | Theorems.hex_ec.hex_a7.Thm_P2M_Formalism_MainNotions_LiftingTheory_h3__zero_1d62a8075150
-- name    : P2M_Formalism_MainNotions_LiftingTheory_h3__zero_1d62a8075150
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:00:26.059482+00:00
-- url     : https://prove2.me/theorems/eca7b8dd-cf56-51bd-b9d8-df93ebdcc047
-- title:
--   P2 M Formalism Main Notions Lifting Theory h3  zero 1d62a8075150: P2 M Formalism Main Notions Lifting Theory h3  zero 1d62a8075150
-- statement:
--   The P2 M Formalism Main Notions Lifting Theory h3  zero 1d62a8075150 construction uses the P2 M Formalism Main Notions Lifting Theory h3  zero 1d62a8075150 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L632-L633
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L632-L633

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Finset
variable {O A LL D : Type} [CommRing O] [CommRing A] [Algebra O A] [Field LL] [Algebra O LL]
  [AddCommGroup D] [Module O D] [Module A D] [IsScalarTower O A D]

theorem P2M_Formalism_MainNotions_LiftingTheory_h3__zero_1d62a8075150 {d : ℕ} (b : Fin d → D) : h3β b (0 : Fin d → O) = 0 := by sorry

alias «Formalism».«MainNotions».«LiftingTheory».«h3β_zero» := P2M_Formalism_MainNotions_LiftingTheory_h3__zero_1d62a8075150
