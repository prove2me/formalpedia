-- Prove2me | Theorems.hex_e0.hex_e0.Thm_GlobalTheory_ExpDeriv_expGL_zero
-- name    : GlobalTheory.ExpDeriv.expGL_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:45:55.958621+00:00
-- url     : https://prove2.me/theorems/e0e0193b-3608-5cc8-9bc9-a5e6bb16881f
-- title:
--   Exp Deriv: exp GL zero
-- statement:
--   The Exp Deriv construction uses the exp GL zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieDerivativeL2InnerProduct.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieDerivativeL2InnerProduct.lean#L19-L20

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeL2InnerProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.ExpDeriv
open Filter Topology GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.ExpDeriv.expGL_zero (X : Lie E a) : expGL X 0 = 1 := by sorry
