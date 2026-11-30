-- Prove2me | Theorems.hex_f5.hex_78.Thm_GlobalTheory_UnfoldingCompare_isChoice_allSome
-- name    : GlobalTheory.UnfoldingCompare.isChoice_allSome
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:12:15.174752+00:00
-- url     : https://prove2.me/theorems/f578bf99-db84-57b1-9c30-6d415dff3710
-- title:
--   Unfolding Compare: is Choice all Some
-- statement:
--   The Unfolding Compare construction uses the is Choice all Some property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FundamentalDomainNeZero.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FundamentalDomainNeZero.lean#L23-L32

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_34.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeTensorUnfolding
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InfiniteCoordinateUnfold
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FundamentalDomainNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnfoldingCompare
open NumberField MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped ENNReal TensorProduct

theorem GlobalTheory.UnfoldingCompare.isChoice_allSome {α β : Type} (P : β → Prop) (T : β → (α → Prop) → Prop)
    (h : ∀ b, IsChoice (T b)) : IsChoice fun K => AllSome P fun b => T b K := by sorry
