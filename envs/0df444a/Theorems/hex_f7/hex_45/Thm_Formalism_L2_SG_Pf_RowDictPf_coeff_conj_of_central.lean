-- Prove2me | Theorems.hex_f7.hex_45.Thm_Formalism_L2_SG_Pf_RowDictPf_coeff_conj_of_central
-- name    : Formalism.L2.SG.Pf.RowDictPf.coeff_conj_of_central
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T13:05:36.168154+00:00
-- url     : https://prove2.me/theorems/f745954e-411e-5608-9ff2-7572ddfca883
-- title:
--   Row Dict Pf: coeff conj of central
-- statement:
--   The Row Dict Pf construction uses the coeff conj of central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/RowDictPf.lean#L154-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/RowDictPf.lean#L154-L159

import Mathlib
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_10.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictCore
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d0.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_GoodRecipPf
import Definitions.hex_b8.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ReductionConjugacy
import Definitions.hex_d4.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ReductionExists
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RConvFExistsPf
import Definitions.hex_82.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeSquareIntegrable_Closed
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_3a.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_CoefLocG
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowDictPf
open Formalism.L2.SG.RowDict
variable {D : D7} (X : HidaSetting D)
open Formalism.MainNotions.BridgeLemma

theorem Formalism.L2.SG.Pf.RowDictPf.coeff_conj_of_central {G : Type*} [Group G] {z : MonoidAlgebra ℂ G} (hz : ∀ a, z * a = a * z)
    (g h : G) : z.coeff (h⁻¹ * g * h) = z.coeff g := by sorry
