-- Prove2me | Theorems.hex_fe.hex_de.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LG__A_pow_const_c3b8e9c78266
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_LG__A_pow_const_c3b8e9c78266
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:05:11.78683+00:00
-- url     : https://prove2.me/theorems/fedefda2-e439-543c-a546-0de3703daff6
-- title:
--   P2 M Formalism Main Notions Unused Slot80 LG  A pow const c3b8e9c78266: P2 M Formalism Main Notions Unused Slot80 LG  A pow const c3b8e9c78266
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 LG  A pow const c3b8e9c78266 construction uses the P2 M Formalism Main Notions Unused Slot80 LG  A pow const c3b8e9c78266 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L424-L431
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L424-L431

import Mathlib
import Definitions.hex_a3.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsOfGrading
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LG
open PowerSeries
variable {O : Type} [CommRing O]
open PowerSeries
variable {O : Type} [CommRing O] {R : Type} [CommRing R] [BinomialRing R] [Algebra R O]
variable [IsDomain O] [CharZero O]
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL Formalism.MainNotions.UnusedSlot80.ToolsR PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_UnusedSlot80_LG__A_pow_const_c3b8e9c78266 (c : PowerSeries O) (s : ℕ) :
    (W.φA ^ s) (fun _ => c) = fun _ => (W.φ₀ ^ s) c := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«LG».«φA_pow_const» := P2M_Formalism_MainNotions_UnusedSlot80_LG__A_pow_const_c3b8e9c78266
