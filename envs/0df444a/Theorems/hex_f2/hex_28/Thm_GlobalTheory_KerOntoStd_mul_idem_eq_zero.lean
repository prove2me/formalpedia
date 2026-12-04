-- Prove2me | Theorems.hex_f2.hex_28.Thm_GlobalTheory_KerOntoStd_mul_idem_eq_zero
-- name    : GlobalTheory.KerOntoStd.mul_idem_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:20:59.874762+00:00
-- url     : https://prove2.me/theorems/f2289ff8-b835-528d-a6ff-6d436e888161
-- title:
--   Ker Onto Std: mul idem eq zero
-- statement:
--   The Ker Onto Std construction uses the mul idem eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsTrivialAtLevelUnitaryTransportSelfDual.lean#L40-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsTrivialAtLevelUnitaryTransportSelfDual.lean#L40-L51

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ba.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FgOfSmulLe
import Definitions.hex_a7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdelicUnitaryTranslateStandardLattice
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_8c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTrivialAtLevelUnitaryTransportSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.KerOntoStd
open GlobalTheory.AdelTranslate GlobalTheory.AdLat GlobalTheory.UnRep
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.KerOntoStd.mul_idem_eq_zero {k M : ℕ} (hk : k.Coprime M) {v : HeightOneSpectrum (𝓞 F)} (hv : (M : 𝓞 F) ∈ v.asIdeal)
    {α : FiniteAdeleRing (𝓞 F) F} (hα : ∀ v', v' ≠ v → α v' = 0) : α * idem F k = 0 := by sorry
