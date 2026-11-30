-- Prove2me | Theorems.hex_fa.hex_7a.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KWP_pp__eq_3a9438b041d0
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_KWP_pp__eq_3a9438b041d0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:58:01.369374+00:00
-- url     : https://prove2.me/theorems/fa7a77ca-b016-502e-8c67-64c2ef0cff78
-- title:
--   P2 M Formalism Main Notions Unused Slot80 KWP pp  eq 3a9438b041d0: P2 M Formalism Main Notions Unused Slot80 KWP pp  eq 3a9438b041d0
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 KWP pp  eq 3a9438b041d0 construction uses the P2 M Formalism Main Notions Unused Slot80 KWP pp  eq 3a9438b041d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsGammaPi0EqPi0Mul.lean#L457-L463
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsGammaPi0EqPi0Mul.lean#L457-L463

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_a7.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGammaPi0EqPi0Mul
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KWP
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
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
open Formalism.MainNotions.LocalTheoryWindows

theorem P2M_Formalism_MainNotions_UnusedSlot80_KWP_pp__eq_3a9438b041d0 (e : ℕ) (JS : Finset ℤ) (f : W.EE) :
    PPγ W e JS f = Polynomial.aeval (γL W) (∏ i ∈ JS.erase 0, fac W e i)
      (Polynomial.aeval (γL W) (∑ k ∈ Finset.range (PD.p ^ e), (Polynomial.X : Polynomial O) ^ k) f) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«KWP».«ppγ_eq» := P2M_Formalism_MainNotions_UnusedSlot80_KWP_pp__eq_3a9438b041d0
