-- Prove2me | Theorems.hex_f9.hex_3b.Thm_P2M_GlobalTheory_FinClsLoc_repr_tmul_apply__285f5ee75122
-- name    : P2M_GlobalTheory_FinClsLoc_repr_tmul_apply__285f5ee75122
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:56.371172+00:00
-- url     : https://prove2.me/theorems/f93bcc85-c051-5f40-a683-49e352ee22b3
-- title:
--   P2 M Global Theory Fin Cls Loc repr tmul apply  285f5ee75122: P2 M Global Theory Fin Cls Loc repr tmul apply  285f5ee75122
-- statement:
--   The P2 M Global Theory Fin Cls Loc repr tmul apply  285f5ee75122 construction uses the P2 M Global Theory Fin Cls Loc repr tmul apply  285f5ee75122 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralConjugationStableStructure.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralConjugationStableStructure.lean#L43-L46

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordL
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntCZero
import Definitions.hex_0c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralConjugationStableStructure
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
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.AwayOrb GlobalTheory.FinClsLoc
open scoped TensorProduct Classical
open IsDedekindDomain
open GlobalTheory GlobalTheory.FinClsLoc
variable {C : Type} [Ring C] [Algebra ℚ C] {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ C)
  (v : HeightOneSpectrum ℤ)

theorem P2M_GlobalTheory_FinClsLoc_repr_tmul_apply__285f5ee75122 (a : v.adicCompletion ℚ) (x : C) (k : κ) :
    (Algebra.TensorProduct.basis (v.adicCompletion ℚ) b).repr (a ⊗ₜ[ℚ] x) k =
      a * algebraMap ℚ (v.adicCompletion ℚ) (b.repr x k) := by sorry

alias «GlobalTheory».«FinClsLoc».«repr_tmul_apply'» := P2M_GlobalTheory_FinClsLoc_repr_tmul_apply__285f5ee75122
