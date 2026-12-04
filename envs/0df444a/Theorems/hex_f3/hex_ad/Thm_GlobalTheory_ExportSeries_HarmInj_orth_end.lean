-- Prove2me | Theorems.hex_f3.hex_ad.Thm_GlobalTheory_ExportSeries_HarmInj_orth_end
-- name    : GlobalTheory.ExportSeries.HarmInj.orth_end
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:00:14.586286+00:00
-- url     : https://prove2.me/theorems/f3ad03a2-7186-58b4-86c7-6a1c90a47934
-- title:
--   Harm Inj: orth end
-- statement:
--   The Harm Inj construction uses the orth end property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarmonicPolynomialEqZeroOfFunction.lean#L477-L509
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarmonicPolynomialEqZeroOfFunction.lean#L477-L509

import Mathlib
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarmonicPolynomialEqZeroOfFunction
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem GlobalTheory.ExportSeries.HarmInj.orth_end {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [Star G]
    (L : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (ev : V →ₗ[ℂ] ℂ) (T : G →* Module.End ℂ V) (Δ P : V) (e A : ℂ) (he : e ≠ 0)
    (hpos : ∀ f, L f f = 0 → f = 0) (hadj : ∀ g F F', L (T g F) F' = L F (T (star g) F'))
    (hcmp : ∀ g, e * L Δ (T g Δ) - A * ev (T g Δ) = 0)
    (hP : P ∈ Submodule.span ℂ (Set.range fun g => T g Δ)) (hv : ∀ g, ev (T g P) = 0) : P = 0 := by sorry
