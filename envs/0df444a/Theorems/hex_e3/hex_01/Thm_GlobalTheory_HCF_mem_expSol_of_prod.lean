-- Prove2me | Theorems.hex_e3.hex_01.Thm_GlobalTheory_HCF_mem_expSol_of_prod
-- name    : GlobalTheory.HCF.mem_expSol_of_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:16:33.570091+00:00
-- url     : https://prove2.me/theorems/e301ae7b-fce5-5be9-9879-69e1d1a7e328
-- title:
--   HCF: mem exp Sol of prod
-- statement:
--   The HCF construction uses the mem exp Sol of prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormLeSupWiderBandGenCentralEigenforms.lean#L34-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormLeSupWiderBandGenCentralEigenforms.lean#L34-L62

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_55.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemExpSolCons
import Definitions.hex_8b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialSolutionSpaceFiniteDimensioStatement
import Definitions.hex_7d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialEqZeroOfEqOnIooStatement
import Definitions.hex_84.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimContinuousNormLeOnIccOfDeterminedStatement
import Definitions.hex_db.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAbsDetMulArchimedeanExpScalarCurveStatement
import Definitions.hex_7b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFiniteFormsGLSpanKilledScalarDerivaStatement
import Definitions.hex_34.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeSupWiderBandGenCentralEigenforms
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open GlobalTheory GlobalTheory.HCF
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.HCF.mem_expSol_of_prod (l : List ℂ) : ∀ (ψ : Sm E a),
    (l.map fun c => scalD E a - algebraMap ℂ (Module.End ℂ (Sm E a)) c).prod ψ = 0 →
    ∀ g : GA E a, (fun x => ψ.1 (g * expCurve E a x)) ∈ expSol l := by sorry
