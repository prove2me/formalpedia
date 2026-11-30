-- Prove2me | Theorems.hex_e0.hex_f3.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivC__Over_over_f4b42b8352b8
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_UnivC__Over_over_f4b42b8352b8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:32:37.177179+00:00
-- url     : https://prove2.me/theorems/e0f3bfe4-ab35-5520-9da0-a9ddd89f03e9
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Univ C  Over over f4b42b8352b8: P2 M Formalism Main Notions Unused Slot80 Univ C  Over over f4b42b8352b8
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Univ C  Over over f4b42b8352b8 construction uses the P2 M Formalism Main Notions Unused Slot80 Univ C  Over over f4b42b8352b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeMembershipPolynomialGamma.lean#L226-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeMembershipPolynomialGamma.lean#L226-L228

import Mathlib
import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_UnusedSlot80_UnivC__Over_over_f4b42b8352b8 (hb : Function.Bijective (algebraMap K₀ K)) (i : ZMod n) :
    Formalism.MainNotions.LiftingTheory.Over W (τOver W hb i) i := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«UnivC».«τOver_over» := P2M_Formalism_MainNotions_UnusedSlot80_UnivC__Over_over_f4b42b8352b8
