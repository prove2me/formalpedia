-- Prove2me | Theorems.hex_db.hex_a7.Thm_GlobalTheory_AdaptedDarboux_dot_comb
-- name    : GlobalTheory.AdaptedDarboux.dot_comb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:32:50.468492+00:00
-- url     : https://prove2.me/theorems/dba70cde-3f10-5c4a-b041-ac17392a31f8
-- title:
--   Adapted Darboux: dot comb
-- statement:
--   The Adapted Darboux construction uses the dot comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdaptedBasisHermitian.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdaptedBasisHermitian.lean#L38-L40

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_68.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormBaseChangeMatrixStatement
import Definitions.hex_cb.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBlockDecompositionHyperbolicStatement
import Definitions.hex_60.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPairSplittingMatrixStatement
import Definitions.hex_b4.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticExtensionSymplecticCoordinatesStatement
import Definitions.hex_89.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedBasisHermitian
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.AdaptedDarboux
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {n₁ d : ℕ}

theorem GlobalTheory.AdaptedDarboux.dot_comb (f f' : Fin n₁ × Fin d → R) (g g' : Fin 2 × Fin d → R) :
    comb f g ⬝ᵥ comb f' g' = f ⬝ᵥ f' + g ⬝ᵥ g' := by sorry
