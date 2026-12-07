-- Prove2me | Theorems.hex_e5.hex_c6.Thm_GlobalTheory_T_adelic_modulus_norm_eq_abs
-- name    : GlobalTheory.T.adelic_modulus_norm_eq_abs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:45:12.983636+00:00
-- url     : https://prove2.me/theorems/e5c6e432-5b15-5342-9801-1ae59f0cf714
-- title:
--   T: adelic modulus norm eq abs
-- statement:
--   The T construction uses the adelic modulus norm eq abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicModulusNormEqAbsStatement.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicModulusNormEqAbsStatement.lean#L14-L16

import Mathlib
import Definitions.hex_10.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicModulusNormEqAbs
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipMat
import Definitions.hex_ba.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicModulusNormEqAbsStatement
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelic_modulus_norm_eq_abs : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (x : (AE F E)ˣ),
    (((adeleClass F).modu (Units.map (Algebra.norm (AF F) : AE F E →* AF F) x) : ℝ≥0) : ℝ) = (absE F E x : ℝ) := by sorry
