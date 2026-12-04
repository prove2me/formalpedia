-- Prove2me | Theorems.hex_f4.hex_e2.Thm_GlobalTheory_HubX_Check_col_empty
-- name    : GlobalTheory.HubX.Check.col_empty
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:18:44.312019+00:00
-- url     : https://prove2.me/theorems/f4e2b130-42fa-5fce-8e45-8c450a7fe58e
-- title:
--   Check: col empty
-- statement:
--   The Check construction uses the col empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TorsionExponentCondition.lean#L124-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TorsionExponentCondition.lean#L124-L129

import Mathlib
import Definitions.hex_5c.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DecompositionInvariantsCondition
import Definitions.hex_19.hex_07.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TorsionExponentCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open Classical
open GlobalTheory GlobalTheory.HubX GlobalTheory.HubX.Check
variable {D : D7}
variable {L : SizeData₂ D} {HW : HWOf D.loc} {R : KillingConditions.RowK} {X : KillingConditions.HubData D}

theorem GlobalTheory.HubX.Check.col_empty (h : Canon L HW R X) (i : D.nd.Loc)
    (hn : ¬ GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes.SplitRowPrime D.host (D.nd.l i)) : (X.dc i).col = ∅ := by sorry
