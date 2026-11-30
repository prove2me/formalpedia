-- Prove2me | Theorems.hex_ef.hex_12.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_jumpsLet_of_win
-- name    : Formalism.MainNotions.UnusedSlot80.PhiPowers.jumpsLet_of_win
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T09:23:48.956749+00:00
-- url     : https://prove2.me/theorems/ef123bbc-4187-466c-b3ee-104ed0cb71a6
-- title:
--   Phi Powers: jumps Let of win
-- statement:
--   The Phi Powers construction uses the jumps Let of win property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpsLetOfWin.lean#L105-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpsLetOfWin.lean#L105-L112

import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.PhiPowers
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.UnusedSlot80.PhiPowers.jumpsLet_of_win (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (hA : A.OK) (T : LocLat G Qp LL O)
    (hT : Formalism.MainNotions.ArcLiftingSetup.Win W A T) :
    Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W T (fun i => Mw A.G₀ A.S A.η (A.ty i)) (fun i => Hw A.G₀ A.S A.η (A.ty i)) := by sorry
