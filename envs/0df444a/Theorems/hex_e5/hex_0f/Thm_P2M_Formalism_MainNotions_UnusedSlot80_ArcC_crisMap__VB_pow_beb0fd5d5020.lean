-- Prove2me | Theorems.hex_e5.hex_0f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcC_crisMap__VB_pow_beb0fd5d5020
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_ArcC_crisMap__VB_pow_beb0fd5d5020
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:24:04.443745+00:00
-- url     : https://prove2.me/theorems/e50fa83a-24f8-5dec-ad18-581919023ec8
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Arc C cris Map  VB pow beb0fd5d5020: P2 M Formalism Main Notions Unused Slot80 Arc C cris Map  VB pow beb0fd5d5020
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Arc C cris Map  VB pow beb0fd5d5020 construction uses the P2 M Formalism Main Notions Unused Slot80 Arc C cris Map  VB pow beb0fd5d5020 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesOfFrame.lean#L436-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesOfFrame.lean#L436-L441

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.ArcC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.PhiPowers
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
open TensorProduct

theorem P2M_Formalism_MainNotions_UnusedSlot80_ArcC_crisMap__VB_pow_beb0fd5d5020 {T₁ T₂ : LocLat G Qp LL O} (f : T₁.V →ₗ[LL] T₂.V) (e : ℕ) (z : T₁.V ⊗[Qp] B) :
    Formalism.MainNotions.TruncatedSeriesCountingBounds.crisMap B f (((φVB PD (LL := LL) (V := T₁.V)) ^ e) z) =
      ((φVB PD (LL := LL) (V := T₂.V)) ^ e) (Formalism.MainNotions.TruncatedSeriesCountingBounds.crisMap B f z) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«ArcC».«crisMap_φVB_pow» := P2M_Formalism_MainNotions_UnusedSlot80_ArcC_crisMap__VB_pow_beb0fd5d5020
