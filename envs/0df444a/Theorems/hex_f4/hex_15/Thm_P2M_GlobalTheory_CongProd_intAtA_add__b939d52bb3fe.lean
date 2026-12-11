-- Prove2me | Theorems.hex_f4.hex_15.Thm_P2M_GlobalTheory_CongProd_intAtA_add__b939d52bb3fe
-- name    : P2M_GlobalTheory_CongProd_intAtA_add__b939d52bb3fe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T05:47:19.308798+00:00
-- url     : https://prove2.me/theorems/f41527a9-50d0-59f8-9c2f-33bc57674e62
-- title:
--   P2 M Global Theory Cong Prod int At A add  b939d52bb3fe: P2 M Global Theory Cong Prod int At A add  b939d52bb3fe
-- statement:
--   The P2 M Global Theory Cong Prod int At A add  b939d52bb3fe construction uses the P2 M Global Theory Cong Prod int At A add  b939d52bb3fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicMatrixCongruentOneAtPrimeMulOfBoth.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicMatrixCongruentOneAtPrimeMulOfBoth.lean#L16-L27

import Mathlib
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_4b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicMatrixCongruentOneAtPrimeMulOfBoth
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.CongProd
open _root_.Formalism.L2.Col GlobalTheory.TwU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {P : HeightOneSpectrum (𝓞 E)}

theorem P2M_GlobalTheory_CongProd_intAtA_add__b939d52bb3fe {a b : E ⊗[F] FiniteAdeleRing (𝓞 F) F} (ha : IntAtA (F := F) P a) (hb : IntAtA (F := F) P b) :
    IntAtA (F := F) P (a + b) := by sorry

alias «GlobalTheory».«CongProd».«intAtA_add₁» := P2M_GlobalTheory_CongProd_intAtA_add__b939d52bb3fe
