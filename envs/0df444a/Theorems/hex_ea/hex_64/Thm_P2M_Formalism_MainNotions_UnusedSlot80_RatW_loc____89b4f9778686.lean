-- Prove2me | Theorems.hex_ea.hex_64.Thm_P2M_Formalism_MainNotions_UnusedSlot80_RatW_loc____89b4f9778686
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_RatW_loc____89b4f9778686
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:29:16.624505+00:00
-- url     : https://prove2.me/theorems/ea6484b5-8958-581b-bdbc-cb39cbf735a7
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Rat W loc    89b4f9778686: P2 M Formalism Main Notions Unused Slot80 Rat W loc    89b4f9778686
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Rat W loc    89b4f9778686 construction uses the P2 M Formalism Main Notions Unused Slot80 Rat W loc    89b4f9778686 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalInputsFromLiterature.lean#L225-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalInputsFromLiterature.lean#L225-L252

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_b4.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalInputsFromLiterature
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.RatW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.RatAlg
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_UnusedSlot80_RatW_loc____89b4f9778686 {A : ArcP n} {a : ZMod n} {e : ℕ} {f : W.EE} {u0 : LetA O n} (hπ : W.π₀ ∈ W.AΔ)
    (hf : algebraMap (LetA O n) W.EE (abelian₂ W A a e) * f = algebraMap (LetA O n) W.EE (letE a * 1 * u0))
    (h : ∃ κ : ℕ, ∃ f₁ f₂ : W.EE, lE W κ * f = f₁ + f₂ ∧
        InFr W a W.π₀ (abelian₂ W A a e) f₁ ∧ InFr W a (W.π₀ * abelian₂ W A a e) 1 f₂) :
    ∃ (k : ℕ) (α : LetA O n), α ∈ W.AΔ ∧
      ((PD.p : ℕ) : LetA O n) ^ k * (letE a * u0) = W.π₀ * α := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«RatW».«loc_π₀» := P2M_Formalism_MainNotions_UnusedSlot80_RatW_loc____89b4f9778686
