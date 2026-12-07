-- Prove2me | Theorems.hex_e8.hex_b2.Thm_GlobalTheory_MtLatConj_levPOf_ext1_apply_eq_units_map_inv
-- name    : GlobalTheory.MtLatConj.levPOf_ext1_apply_eq_units_map_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:08:24.034642+00:00
-- url     : https://prove2.me/theorems/e8b2fa57-cde7-5673-8400-306cffe8f349
-- title:
--   Mt Lat Conj: lev POf ext1 apply eq units map inv
-- statement:
--   The Mt Lat Conj construction uses the lev POf ext1 apply eq units map inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LevelCharacterApplyEqLevelFunctionSwap.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LevelCharacterApplyEqLevelFunctionSwap.lean#L30-L36

import Definitions.hex_10.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapVVSymmMapVV
import Definitions.hex_ef.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientMapUniqueBijectiveComplexExtensionStatement
import Definitions.hex_0c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActOfMemGfC
import Definitions.hex_3d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelCharacterApplyEqLevelFunctionSwap
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ExportSeries GlobalTheory.ConjTwist GlobalTheory.SeriesTie.Scale
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.MtLatConj
variable {D : D7}

theorem GlobalTheory.MtLatConj.levPOf_ext1_apply_eq_units_map_inv {r : ℕ} {Pg : Finset (Pl D.host.E)} (P : LevelP Pg r ℂ) {τ : ℂ ≃+* ℂ}
    (hP : ∀ p, τ ((P.chi p : ℂˣ) : ℂ) = ((P.chi p : ℂˣ) : ℂ)) (g : G0 Pg r) :
    τ ((Formalism.L2.DIV.ext1 P.H P.chi g : ℂˣ) : ℂ) = ((Formalism.L2.DIV.ext1 P.H P.chi g : ℂˣ) : ℂ) := by sorry
