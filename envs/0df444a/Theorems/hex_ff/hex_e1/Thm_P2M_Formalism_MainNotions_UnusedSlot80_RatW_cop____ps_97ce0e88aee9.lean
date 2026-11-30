-- Prove2me | Theorems.hex_ff.hex_e1.Thm_P2M_Formalism_MainNotions_UnusedSlot80_RatW_cop____ps_97ce0e88aee9
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_RatW_cop____ps_97ce0e88aee9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:29:08.904579+00:00
-- url     : https://prove2.me/theorems/ffe14f66-7bbc-56d6-beea-afe9cac55455
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Rat W cop    ps 97ce0e88aee9: P2 M Formalism Main Notions Unused Slot80 Rat W cop    ps 97ce0e88aee9
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Rat W cop    ps 97ce0e88aee9 construction uses the P2 M Formalism Main Notions Unused Slot80 Rat W cop    ps 97ce0e88aee9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalInputsFromLiterature.lean#L154-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalInputsFromLiterature.lean#L154-L171

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_b4.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalInputsFromLiterature
import Theorems.hex_d4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot80_KL_ps_mem
import Theorems.hex_96.hex_b2.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_ps_mem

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

theorem P2M_Formalism_MainNotions_UnusedSlot80_RatW_cop____ps_97ce0e88aee9 (hT : Formalism.MainNotions.WachCoordinates.ToolsAlg W)
    (hw : ∃ w : (LetA O n)ˣ, W.π₀ = (w : LetA O n) * letπ ^ (PD.p - 1)) (hπ : W.π₀ ∈ W.AΔ) (s : ℕ) :
    Cop ((PD.p : ℕ) : ↥W.AΔ) (⟨W.π₀, hπ⟩ : ↥W.AΔ) ⟨ps W s, ps_mem W hπ s⟩ := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«RatW».«cop_π₀_ps» := P2M_Formalism_MainNotions_UnusedSlot80_RatW_cop____ps_97ce0e88aee9
