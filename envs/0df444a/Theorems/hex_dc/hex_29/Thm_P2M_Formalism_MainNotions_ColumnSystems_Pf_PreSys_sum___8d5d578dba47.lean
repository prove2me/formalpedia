-- Prove2me | Theorems.hex_dc.hex_29.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_PreSys_sum___8d5d578dba47
-- name    : P2M_Formalism_MainNotions_ColumnSystems_Pf_PreSys_sum___8d5d578dba47
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T17:42:03.739614+00:00
-- url     : https://prove2.me/theorems/dc29f9ca-d02c-51e5-a60e-2b98c24321a7
-- title:
--   P2 M Formalism Main Notions Column Systems Pf Pre Sys sum   8d5d578dba47: P2 M Formalism Main Notions Column Systems Pf Pre Sys sum   8d5d578dba47
-- statement:
--   The P2 M Formalism Main Notions Column Systems Pf Pre Sys sum   8d5d578dba47 construction uses the P2 M Formalism Main Notions Column Systems Pf Pre Sys sum   8d5d578dba47 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SumMulLe.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SumMulLe.lean#L37-L39

import Definitions.hex_92.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialSumEqProdTensor
import Definitions.hex_ac.hex_31.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SumMulLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {w : O} {mu : ℝ} {β : GlobalTheory X}
  {L : LvDat C0 CE1 CE2 mu X β} {G : ∀ j, MvPolynomial (Fin (2 * segS X.TT j + 1) × Fin X.m) (KK O)} {Std : MonH X}

theorem P2M_Formalism_MainNotions_ColumnSystems_Pf_PreSys_sum___8d5d578dba47 (P : PreSys C0 CE1 CE2 X O w mu β L G Std) (F : P.κ → ℕ) :
    ∑ a, F a = (∑ j, ∑ a, F (Sum.inl ⟨j, a⟩)) + ((∑ j, ∑ i, F (Sum.inr (Sum.inl ⟨j, i⟩))) + ∑ a, F (Sum.inr (Sum.inr a))) := by sorry

alias «Formalism».«MainNotions».«ColumnSystems».«Pf».«PreSys».«sum_κ» := P2M_Formalism_MainNotions_ColumnSystems_Pf_PreSys_sum___8d5d578dba47
