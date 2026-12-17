-- Prove2me | Theorems.hex_e1.hex_ce.Thm_GlobalTheory_TwV_AwayCpl_frames_away
-- name    : GlobalTheory.TwV.AwayCpl.frames_away
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:54:05.281155+00:00
-- url     : https://prove2.me/theorems/e1ce4695-8378-5467-be8e-547e514130bd
-- title:
--   Away Cpl: frames away
-- statement:
--   The Away Cpl construction uses the frames away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumDependsOnlyAtBadPlacesFirstCoupledSte.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumDependsOnlyAtBadPlacesFirstCoupledSte.lean#L15-L19

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_dc.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointsSameBadComponentsSameLocalizationStatement
import Definitions.hex_61.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartFunctionalEqOfAgreeBadPlacesAllStepsStatement
import Definitions.hex_be.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointsFramesCongrAwayFromBadPrimesStatement
import Definitions.hex_44.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CongruentOneMemStepLevelsCharacterOneStatement
import Definitions.hex_55.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameLocalCharacterDetCongruentOneEqOneStatement
import Definitions.hex_bc.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsVectorPrescribedResiduesInFramesStatement
import Definitions.hex_e7.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoupledStepLocalDatumInvariantCosetMoveStatement
import Definitions.hex_1a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumDependsOnlyAtBadPlacesFirstCoupledSte
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_aa.hex_00.Thm_GlobalTheory_AwayFr_frames_away
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.AwayCpl

theorem GlobalTheory.TwV.AwayCpl.frames_away : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => ∀ j (hj : j ≤ D.R.m) β x x₁ p p₁,
    IsPtAd A a j hj β x p → IsPtAd A a j hj β x₁ p₁ →
    (∀ v ∈ plUnder D.host.F (ssRec t u μ), bc (prV (E := D.host.E) v) x₁.1 = bc (prV (E := D.host.E) v) x.1) →
    ∀ P : SB t μ, ∃ k : GLint t.X.E (D.R.N j) P.1, frsF t.sel (t.tup μ) p₁ P = frsF t.sel (t.tup μ) p P * k.1 ∧
      ∀ s l, IntAt P.1 ((((qOf P.1 : ℕ) : t.X.E) ^ ((t.cst μ).D P))⁻¹ * (k.1 (Pi.single s 1) l - (Pi.single s 1 : Sp t.X.E (D.R.N j)) l))) := by sorry
