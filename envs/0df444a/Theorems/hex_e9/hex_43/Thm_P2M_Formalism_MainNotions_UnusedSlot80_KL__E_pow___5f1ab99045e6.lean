-- Prove2me | Theorems.hex_e9.hex_43.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KL__E_pow___5f1ab99045e6
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_KL__E_pow___5f1ab99045e6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:05:08.108185+00:00
-- url     : https://prove2.me/theorems/e9430103-cf3d-5e55-8de0-53f0e566a948
-- title:
--   P2 M Formalism Main Notions Unused Slot80 KL  E pow   5f1ab99045e6: P2 M Formalism Main Notions Unused Slot80 KL  E pow   5f1ab99045e6
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 KL  E pow   5f1ab99045e6 construction uses the P2 M Formalism Main Notions Unused Slot80 KL  E pow   5f1ab99045e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/KillerLevCoreOf.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/KillerLevCoreOf.lean#L68-L73

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_43.hex_cf.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlgebraMapUnitZpow
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KL
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE

theorem P2M_Formalism_MainNotions_UnusedSlot80_KL__E_pow___5f1ab99045e6 (g : W.Gam) (k : ℕ) (a : LetA O n) : (W.γE g ^ k) (ιE a) = ιE ((W.γA g ^ k) a) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«KL».«γE_pow_ι» := P2M_Formalism_MainNotions_UnusedSlot80_KL__E_pow___5f1ab99045e6
