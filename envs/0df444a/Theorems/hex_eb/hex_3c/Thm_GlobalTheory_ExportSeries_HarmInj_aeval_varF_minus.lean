-- Prove2me | Theorems.hex_eb.hex_3c.Thm_GlobalTheory_ExportSeries_HarmInj_aeval_varF_minus
-- name    : GlobalTheory.ExportSeries.HarmInj.aeval_varF_minus
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:59:04.102072+00:00
-- url     : https://prove2.me/theorems/eb3c5c90-c9f1-5cae-a275-5b116b8dc436
-- title:
--   Harm Inj: aeval var F minus
-- statement:
--   The Harm Inj construction uses the aeval var F minus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarmonicPolynomialEqZeroOfFunction.lean#L231-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarmonicPolynomialEqZeroOfFunction.lean#L231-L236

import Mathlib
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarmonicPolynomialEqZeroOfFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ExportSeries GlobalTheory.ExportSeries.HarmInj
open GlobalTheory.JointHarm GlobalTheory.JointHarm.DeltaEig

theorem GlobalTheory.ExportSeries.HarmInj.aeval_varF_minus {D : D7} {m n : ℕ} (p : D.what₂.Tau → ℕ) (y : GLR D n) (τ : D.what₂.Tau) (j c : ℕ)
    (him : p τ + j < m) (hjn : j < n) (hc : c < n) :
    MvPolynomial.aeval (fockPt p y) (varF τ (p τ + j) c : PolF D m n) =
      ((y τ)⁻¹).val (Fin.rev ⟨j, hjn⟩) ⟨c, hc⟩ := by sorry
