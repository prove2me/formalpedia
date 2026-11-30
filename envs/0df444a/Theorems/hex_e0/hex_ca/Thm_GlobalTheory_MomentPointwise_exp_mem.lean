-- Prove2me | Theorems.hex_e0.hex_ca.Thm_GlobalTheory_MomentPointwise_exp_mem
-- name    : GlobalTheory.MomentPointwise.exp_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:56:22.774628+00:00
-- url     : https://prove2.me/theorems/e0ca622d-bbaf-5084-8c64-5e168f990e27
-- title:
--   Moment Pointwise: exp mem
-- statement:
--   The Moment Pointwise construction uses the exp mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselCayleySideBound.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselCayleySideBound.lean#L40-L45

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_f1.hex_5f.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorAbsoluteOfExplicit
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_4f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionExpandMatrixUnitsStatement
import Definitions.hex_98.hex_87.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLieUnitaryElementSimpleRootStatement
import Definitions.hex_00.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasicStatement
import Definitions.hex_f9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrechetContinuousContinuousOnOrbitHasDerivAtStatement
import Definitions.hex_3e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothMapsClosureStatement
import Definitions.hex_ae.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCayleySideBound
import Theorems.hex_dc.hex_3f.Thm_Formalism_FourierDecayAlt_P_B4_exp_mem
import Theorems.hex_25.hex_8d.Thm_Formalism_FourierDecayAlt_P_B5_exp_mem
import Theorems.hex_e8.hex_67.Thm_Formalism_FourierDecayAlt_P_B6_exp_mem
import Theorems.hex_f9.hex_7d.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_exp_mem
import Theorems.hex_9b.hex_1a.Thm_GlobalTheory_DerivedAction_exp_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.MomentPointwise

theorem GlobalTheory.MomentPointwise.exp_mem {k r : ℕ} {X : Mx k r} (hX : PI.UpqRep.InLieHpk k r X) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • X) ∈ GG k r := by sorry
