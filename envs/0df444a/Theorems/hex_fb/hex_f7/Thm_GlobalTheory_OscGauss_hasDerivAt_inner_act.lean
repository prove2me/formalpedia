-- Prove2me | Theorems.hex_fb.hex_f7.Thm_GlobalTheory_OscGauss_hasDerivAt_inner_act
-- name    : GlobalTheory.OscGauss.hasDerivAt_inner_act
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:44:08.560871+00:00
-- url     : https://prove2.me/theorems/fbf779c2-8ee2-5c52-8e45-4fc54be007fe
-- title:
--   Osc Gauss: has Deriv At inner act
-- statement:
--   The Osc Gauss construction uses the has Deriv At inner act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOscillatorRepresentationUnitaryCover.lean#L125-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOscillatorRepresentationUnitaryCover.lean#L125-L154

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_87.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegBaseY
import Definitions.hex_2b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockExistsUniqueGaussianVectorStatement
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerGaussianVectorsFockSpaceStatement
import Definitions.hex_94.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitDetOneSubConjTransposeMulContractionsStatement
import Definitions.hex_e4.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussianInnerEqInvariantKernelStatement
import Definitions.hex_26.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRepOfActionOnTotalFamilyStatement
import Definitions.hex_ab.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseSpanCoherentVectorsFockStatement
import Definitions.hex_2e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtOfWeakDerivOnInvariantTotalSetStatement
import Definitions.hex_1e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOscillatorGaussianKernelRightStatement
import Definitions.hex_79.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussianVectorAnnihilatorEquationsStatement
import Definitions.hex_ad.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtInnerPolynomialMovingGaussianStatement
import Definitions.hex_04.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerLieActionAdjointGaussianPolynomialStatement
import Definitions.hex_3b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtGaussianParametersAtIdentityStatement
import Definitions.hex_01.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOscillatorRepresentationUnitaryCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.OscGauss
variable {P Q : ℕ}

theorem GlobalTheory.OscGauss.hasDerivAt_inner_act (T0 : GrpData P Q) (F : Fock (Ix P Q)) {Z : Mat P Q} (hZ : Z ∈ upq P Q)
    (f : MvPolynomial (Ix P Q) ℂ) (c : ℂ) {A : Matrix (Fin P) (Fin Q) ℂ} (h : (1 - Aᴴ * A).PosDef)
    (x : Ix P Q → ℂ) :
    HasDerivAt (fun t : ℝ => inner ℂ (F.ι f) (vec F (act T0 (T0.expt (t • Z)) (base c h x))))
      (inner ℂ (F.ι (omAct0 P Q (adjZ Z) f)) (vec F (base c h x))) 0 := by sorry
