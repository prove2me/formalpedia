-- Prove2me | Theorems.hex_fb.hex_0d.Thm_Formalism_MainNotions_UnusedSlot80_KL_cong_pow
-- name    : Formalism.MainNotions.UnusedSlot80.KL.cong_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:53:05.533397+00:00
-- url     : https://prove2.me/theorems/fb0dcbdd-e303-5fec-8398-19061ee7c089
-- title:
--   KL: cong pow
-- statement:
--   The KL construction uses the cong pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/KillerLevCoreOf.lean#L241-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/KillerLevCoreOf.lean#L241-L245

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

theorem Formalism.MainNotions.UnusedSlot80.KL.cong_pow {s : ℕ} {x y : LetA O n} (hx : x ∈ W.AΔ) (hy : y ∈ W.AΔ) (h : Cong W s x y) (k : ℕ) :
    Cong W s (x ^ k) (y ^ k) := by sorry
