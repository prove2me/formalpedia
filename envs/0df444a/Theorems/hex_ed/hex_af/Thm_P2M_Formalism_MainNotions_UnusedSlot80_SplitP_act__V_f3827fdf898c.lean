-- Prove2me | Theorems.hex_ed.hex_af.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SplitP_act__V_f3827fdf898c
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_SplitP_act__V_f3827fdf898c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:28:46.274061+00:00
-- url     : https://prove2.me/theorems/edaf2a98-d9d9-5f5a-8dfe-d15c215938e1
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Split P act  V f3827fdf898c: P2 M Formalism Main Notions Unused Slot80 Split P act  V f3827fdf898c
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Split P act  V f3827fdf898c construction uses the P2 M Formalism Main Notions Unused Slot80 Split P act  V f3827fdf898c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FilCrisTriv.lean#L77-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FilCrisTriv.lean#L77-L82

import Definitions.hex_b7.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_StrictSesLetter
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_a7.hex_60.Def_Formalism_SharpRestriction_LevelLetterCocycles_FilCrisTriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SplitP
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.TruncatedSeriesCountingBounds
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
variable {V V' : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
    {ρ : Representation LL G V} (f : V →ₗ[LL] V')

theorem P2M_Formalism_MainNotions_UnusedSlot80_SplitP_act__V_f3827fdf898c (g : G) (z : V ⊗[Qp] B) :
    actVdR PD ρ g (ιV PD (LL := LL) (V := V) z) = ιV PD (LL := LL) (V := V) (actVB PD ρ g z) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«SplitP».«act_ιV» := P2M_Formalism_MainNotions_UnusedSlot80_SplitP_act__V_f3827fdf898c
