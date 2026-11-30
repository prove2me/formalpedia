-- Prove2me | Theorems.hex_e5.hex_27.Thm_GlobalTheory_GaugeRef_IsTransport_isHaar
-- name    : GlobalTheory.GaugeRef.IsTransport.isHaar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:47:31.228827+00:00
-- url     : https://prove2.me/theorems/e52738d2-5ea2-5576-8cee-166f16f126c0
-- title:
--   Is Transport: is Haar
-- statement:
--   The Is Transport construction uses the is Haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBasisInvariantHaarFamilyAdelicUnitary.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBasisInvariantHaarFamilyAdelicUnitary.lean#L68-L72

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_f4.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryGroupPointsEquivOfChangeOfBasisStatement
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_2d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBasisInvariantHaarFamilyAdelicUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open Formalism.UG (cT cT_mul cT_one bc UJ)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeRef
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {M : ℕ}

theorem GlobalTheory.GaugeRef.IsTransport.isHaar {J₀ J : Matrix (Fin M) (Fin M) E} {μ : Measure (HA (AF F) σ J)}
    (h : IsTransport σ J₀ J μ) : μ.IsHaarMeasure := by sorry
