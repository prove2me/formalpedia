-- Prove2me | Theorems.hex_fb.hex_dd.Thm_GlobalTheory_VacResNonvan_symp_vecMulVec_self_eq_zero
-- name    : GlobalTheory.VacResNonvan.symp_vecMulVec_self_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:50:55.356718+00:00
-- url     : https://prove2.me/theorems/fbdd61e7-aee5-5c22-87b3-f55735d6b7ae
-- title:
--   Vac Res Nonvan: symp vec Mul Vec self eq zero
-- statement:
--   The Vac Res Nonvan construction uses the symp vec Mul Vec self eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCoordinateInjectionAdapted.lean#L22-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCoordinateInjectionAdapted.lean#L22-L34

import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_62.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCoordinateInjectionAdapted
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
open scoped GlobalTheory.VacAny
open GlobalTheory GlobalTheory.VacResNonvan

theorem GlobalTheory.VacResNonvan.symp_vecMulVec_self_eq_zero (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E]
    (σ : E →ₐ[F] E) {n d : ℕ} (J : Matrix (Fin n) (Fin n) E) (JW : Matrix (Fin d) (Fin d) E) (ξ : AE F E)
    (x : Fin n → E) (hx : form σ J x x = 0) (a b : Fin d → AE F E) :
    symp (R := AF F) (cA σ) ξ (incM F J) (incM F JW) (Matrix.vecMulVec (incV F x) a)
      (Matrix.vecMulVec (incV F x) b) = 0 := by sorry
