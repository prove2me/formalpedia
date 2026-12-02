-- Prove2me | Theorems.hex_df.hex_34.Thm_GlobalTheory_ClassFin_cf_of_ss
-- name    : GlobalTheory.ClassFin.cf_of_ss
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:56:59.993558+00:00
-- url     : https://prove2.me/theorems/df34cdd7-5c60-53f6-9248-4db2e7877396
-- title:
--   Class Fin: cf of ss
-- statement:
--   The Class Fin construction uses the cf of ss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ClassFinitenessCompletelyReducible.lean#L31-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ClassFinitenessCompletelyReducible.lean#L31-L151

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_b3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatZariskiClosurePointsIsGroupStatement
import Definitions.hex_ca.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatMemRatZariskiClosurePointsStatement
import Definitions.hex_95.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsFiniteAdeleLikePairElementary
import Definitions.hex_37.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorStabiliserClosedSLOrbitStatement
import Definitions.hex_3a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SpecialLinearClassNumberOneAdelicStatement
import Definitions.hex_bc.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteIntegralClassesClosedOrbitStatement
import Definitions.hex_d0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MatrixKroneckerPowerTensorActionAlgebra
import Definitions.hex_52.hex_26.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatPolyEvalEqTensorPowerSumRightActionStatement
import Definitions.hex_7b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ClassFinitenessCompletelyReducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.cf_of_ss : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)) (R : Type) [CommRing R] [Algebra ℚ R] (R₀ : Subring R), IsQGroup Γ → SS Γ → AdelicPair R R₀ → CF Γ R R₀ := by sorry
