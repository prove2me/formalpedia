-- Prove2me | Theorems.hex_e1.hex_e7.Thm_P2M_GlobalTheory_FinClsLoc_eq_sum_tmul__ea8041f07e85
-- name    : P2M_GlobalTheory_FinClsLoc_eq_sum_tmul__ea8041f07e85
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:31:11.573441+00:00
-- url     : https://prove2.me/theorems/e1e72e5d-93dc-52bf-9905-f9b054f359d4
-- title:
--   P2 M Global Theory Fin Cls Loc eq sum tmul  ea8041f07e85: P2 M Global Theory Fin Cls Loc eq sum tmul  ea8041f07e85
-- statement:
--   The P2 M Global Theory Fin Cls Loc eq sum tmul  ea8041f07e85 construction uses the P2 M Global Theory Fin Cls Loc eq sum tmul  ea8041f07e85 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralConjugationStableStructure.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralConjugationStableStructure.lean#L48-L52

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordL
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntCZero
import Definitions.hex_0c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralConjugationStableStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.AwayOrb GlobalTheory.FinClsLoc
open scoped TensorProduct Classical
open IsDedekindDomain
open GlobalTheory GlobalTheory.FinClsLoc
variable {C : Type} [Ring C] [Algebra ℚ C] {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ C)
  (v : HeightOneSpectrum ℤ)

theorem P2M_GlobalTheory_FinClsLoc_eq_sum_tmul__ea8041f07e85 (y : v.adicCompletion ℚ ⊗[ℚ] C) :
    y = ∑ i, (Algebra.TensorProduct.basis (v.adicCompletion ℚ) b).repr y i ⊗ₜ[ℚ] b i := by sorry

alias «GlobalTheory».«FinClsLoc».«eq_sum_tmul'» := P2M_GlobalTheory_FinClsLoc_eq_sum_tmul__ea8041f07e85
