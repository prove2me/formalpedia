-- Prove2me | Theorems.hex_ef.hex_a2.Thm_GlobalTheory_UnitOverP_exists_gen
-- name    : GlobalTheory.UnitOverP.exists_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T22:56:55.178163+00:00
-- url     : https://prove2.me/theorems/efa229ec-7540-54ce-84b7-12f30266c3b7
-- title:
--   Unit Over P: exists gen
-- statement:
--   The Unit Over P construction uses the exists gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValMulSqrtUnit.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValMulSqrtUnit.lean#L29-L38

import Mathlib
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsInertTop
import Definitions.hex_4c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasInfExpMulOfIsOpenKer
import Definitions.hex_32.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfExpIffHasInfQ
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_0e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpOfOrder
import Definitions.hex_d3.hex_84.Def_Formalism_LocalToGlobal_UnitaryNorms_CharProd
import Definitions.hex_0a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCharLocPowEqOneOnLocalUnitsStatement
import Definitions.hex_84.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationEmbeddingGeneratorEqOneStatement
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationSqrtAbsNormEqOneStatement
import Definitions.hex_39.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValMulSqrtUnit
import Theorems.hex_b4.hex_7c.Thm_GlobalTheory_AutFunCounterexample_exists_gen
import Theorems.hex_ff.hex_3b.Thm_GlobalTheory_InertTrivial_exists_gen
import Theorems.hex_c7.hex_9a.Thm_GlobalTheory_Ker_HatLat_exists_gen
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ExportSeries (Base Twist Weight PairRep GLR detChar detFam fockGL harm harmLat IsCoefRing finPt series idem)
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SingleDatum
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.UnitOverP

theorem GlobalTheory.UnitOverP.exists_gen {K : Type} [Field K] [NumberField K] (P : HeightOneSpectrum (𝓞 K)) :
    ∃ h : ℕ, 0 < h ∧ ∃ α : 𝓞 K, Ideal.span {α} = P.asIdeal ^ h := by sorry
