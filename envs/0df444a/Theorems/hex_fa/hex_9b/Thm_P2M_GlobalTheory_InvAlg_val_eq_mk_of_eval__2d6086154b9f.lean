-- Prove2me | Theorems.hex_fa.hex_9b.Thm_P2M_GlobalTheory_InvAlg_val_eq_mk_of_eval__2d6086154b9f
-- name    : P2M_GlobalTheory_InvAlg_val_eq_mk_of_eval__2d6086154b9f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:18:46.542613+00:00
-- url     : https://prove2.me/theorems/fa9b35a8-197a-5257-b847-b41f0217ae08
-- title:
--   P2 M Global Theory Inv Alg val eq mk of eval  2d6086154b9f: P2 M Global Theory Inv Alg val eq mk of eval  2d6086154b9f
-- statement:
--   The P2 M Global Theory Inv Alg val eq mk of eval  2d6086154b9f construction uses the P2 M Global Theory Inv Alg val eq mk of eval  2d6086154b9f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicCompletionRingInjectiveInvariantsOfModule.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicCompletionRingInjectiveInvariantsOfModule.lean#L60-L65

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_62.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPowCompAdicCompletionMapToQuotientPow
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionRingInjectiveInvariantsOfModule
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.InvAlg

theorem P2M_GlobalTheory_InvAlg_val_eq_mk_of_eval__2d6086154b9f {R : Type} [CommRing R] (I : Ideal R) (y : AdicCompletion I R) (n : ℕ) (b : R)
    (h : AdicCompletion.evalₐ I n y = Ideal.Quotient.mk _ b) :
    y.val n = Submodule.Quotient.mk b := by sorry

alias «GlobalTheory».«InvAlg».«val_eq_mk_of_evalₐ» := P2M_GlobalTheory_InvAlg_val_eq_mk_of_eval__2d6086154b9f
