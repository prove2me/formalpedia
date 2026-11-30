-- Prove2me | Theorems.hex_f0.hex_f8.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2__pow_lsmul_0f8d8355434d
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_Relay2__pow_lsmul_0f8d8355434d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:13:52.470958+00:00
-- url     : https://prove2.me/theorems/f0f83269-6e3d-58c7-980d-9b717b879f22
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Relay2  pow lsmul 0f8d8355434d: P2 M Formalism Main Notions Unused Slot80 Relay2  pow lsmul 0f8d8355434d
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Relay2  pow lsmul 0f8d8355434d construction uses the P2 M Formalism Main Notions Unused Slot80 Relay2  pow lsmul 0f8d8355434d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L274-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L274-L276

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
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
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Relay2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_UnusedSlot80_Relay2__pow_lsmul_0f8d8355434d (T : LocLat G Qp LL O) (e k : ℕ) (x : W.DD T) :
    ((W.φD T) ^ e) (Formalism.MainNotions.ArcLiftingSetup.lA W ^ k • x) = Formalism.MainNotions.ArcLiftingSetup.lA W ^ k • ((W.φD T) ^ e) x := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«Relay2».«φpow_lsmul» := P2M_Formalism_MainNotions_UnusedSlot80_Relay2__pow_lsmul_0f8d8355434d
