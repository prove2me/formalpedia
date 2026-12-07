-- Prove2me | Theorems.hex_ea.hex_29.Thm_GlobalTheory_BCT_RatPt_ratGL_mem_UA
-- name    : GlobalTheory.BCT.RatPt.ratGL_mem_UA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:56:07.356767+00:00
-- url     : https://prove2.me/theorems/ea29dc78-1a3b-5579-a509-57bc2469a954
-- title:
--   Rat Pt: rat GL mem UA
-- statement:
--   The Rat Pt construction uses the rat GL mem UA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDefiniteUnitaryRationalPointFiniteAndInfin.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDefiniteUnitaryRationalPointFiniteAndInfin.lean#L21-L31

import Mathlib
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSplitFinMulSplitInf
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryFinitePartMulInjectiveRange
import Definitions.hex_da.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDefiniteUnitaryRationalPointFiniteAndInfin
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TrKer
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.RatPt
open GlobalTheory.BCT.TrKer GlobalTheory.BCT.FinPart

theorem GlobalTheory.BCT.RatPt.ratGL_mem_UA {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (γ : UE E n) :
    ratGL E n γ.1 ∈ UA E n := by sorry
