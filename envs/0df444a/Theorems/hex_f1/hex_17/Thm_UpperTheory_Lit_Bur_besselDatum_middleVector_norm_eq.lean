-- Prove2me | Theorems.hex_f1.hex_17.Thm_UpperTheory_Lit_Bur_besselDatum_middleVector_norm_eq
-- name    : UpperTheory.Lit.Bur.besselDatum_middleVector_norm_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:27:20.003496+00:00
-- url     : https://prove2.me/theorems/f117ab17-28c6-593a-8c6f-ea9cb065f750
-- title:
--   Bur: bessel Datum middle Vector norm eq
-- statement:
--   The Bur construction uses the bessel Datum middle Vector norm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/SepGap.lean#L108-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/SepGap.lean#L108-L126

import Mathlib
import Definitions.hex_34.hex_29.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_BurGapOfHyp
import Definitions.hex_7d.hex_bc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_GapArith
import Definitions.hex_3d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeparationLineOfBessel
import Definitions.hex_41.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsBesselFrameOfBesselDatumRealPlaceStatement
import Definitions.hex_39.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardCharTraceSingleRealPlaceStatement
import Definitions.hex_92.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselCharacterRealPlaceUnipotentEqTraceStatement
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopLineFromSeparation
import Definitions.hex_3b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactorisationFromTopLine
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_38.hex_16.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_SepGap
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_89.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Test_herm
import Theorems.hex_12.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_herm
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_a6.hex_8a.Thm_PI_TwNormLat_W_herm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur
open Matrix
open scoped ComplexOrder
variable {D : D7}

theorem UpperTheory.Lit.Bur.besselDatum_middleVector_norm_eq {A B : HSp D} {c : ℕ} {ε : D.host.E} (d : HermitianOrthogonalExtensionData A B c ε) (hε : ε ≠ 0) (ρ : ℕ)
    (h : c = 2 * ρ + 1) (τ : D.what₂.Tau) :
    Formalism.QuantumDeterminants.herm (gramAt D B τ) (fun k => tauE D τ ((d.besDat hε ρ h).z k))
      (fun k => tauE D τ ((d.besDat hε ρ h).z k)) = tauE D τ ε := by sorry
