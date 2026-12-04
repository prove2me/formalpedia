-- Prove2me | Theorems.hex_e8.hex_bc.Thm_GlobalTheory_HeisOrbitSmoothLeft_opLl_archCo
-- name    : GlobalTheory.HeisOrbitSmoothLeft.opLl_archCo
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:37:29.611119+00:00
-- url     : https://prove2.me/theorems/e8bce659-5f88-5ef3-8ba0-f61d971dde9c
-- title:
--   Heis Orbit Smooth Left: op Ll arch Co
-- statement:
--   The Heis Orbit Smooth Left construction uses the op Ll arch Co property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ArchimedeanDarbouxCoordsOneParamOrbitSmooth.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ArchimedeanDarbouxCoordsOneParamOrbitSmooth.lean#L51-L53

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_85.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubSelf
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_57.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DOpDef
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffOfContinuousOneParameter
import Definitions.hex_84.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOrbitCoefficientSmooth
import Definitions.hex_44.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchimedeanDarbouxCoordsOneParamOrbitSmooth
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix
open scoped Classical
open GlobalTheory.HeisOrbit GlobalTheory.HeisOrbitSmooth
noncomputable section
open GlobalTheory GlobalTheory.HeisOrbitSmoothLeft
open scoped ContDiff
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
local notation "Vs" κ => (κ → mixedEmbedding.mixedSpace F) × (κ → mixedEmbedding.mixedSpace F)

theorem GlobalTheory.HeisOrbitSmoothLeft.opLl_archCo (M : Model σ X W) (g : Matrix (Fin n) (Fin n) (AE F E)) {x : Matrix (Fin n) (Fin d) (AE F E)}
    (hx : At (evI F) x) : opLl M g (GlobalTheory.HeisOrbit.archCo M.co x) = GlobalTheory.HeisOrbit.archCo M.co (g * x) := by sorry
