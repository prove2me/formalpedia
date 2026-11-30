-- Prove2me | Theorems.hex_fb.hex_01.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2__D_comm_1bfea21d005e
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_Relay2__D_comm_1bfea21d005e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:06:42.413368+00:00
-- url     : https://prove2.me/theorems/fb011b23-1d9d-5ad8-9f2c-669c0e645768
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Relay2  D comm 1bfea21d005e: P2 M Formalism Main Notions Unused Slot80 Relay2  D comm 1bfea21d005e
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Relay2  D comm 1bfea21d005e construction uses the P2 M Formalism Main Notions Unused Slot80 Relay2  D comm 1bfea21d005e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L41-L43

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

theorem P2M_Formalism_MainNotions_UnusedSlot80_Relay2__D_comm_1bfea21d005e (T : LocLat G Qp LL O) (g h : W.Gam) (x : W.DD T) :
    W.γD T g (W.γD T h x) = W.γD T h (W.γD T g x) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«Relay2».«γD_comm» := P2M_Formalism_MainNotions_UnusedSlot80_Relay2__D_comm_1bfea21d005e
