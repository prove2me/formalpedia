-- Prove2me | Theorems.hex_e4.hex_2e.Thm_GlobalTheory_RedFrame_upperLeftBlock_eq_submatrix_of_rank_eq
-- name    : GlobalTheory.RedFrame.upperLeftBlock_eq_submatrix_of_rank_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:28:24.553151+00:00
-- url     : https://prove2.me/theorems/e42e1d0f-5a39-533a-9c33-a203092ce32a
-- title:
--   Red Frame: upper Left Block eq submatrix of rank eq
-- statement:
--   The Red Frame construction uses the upper Left Block eq submatrix of rank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GoodAtReductionConjugatedUnitaryElement.lean#L175-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GoodAtReductionConjugatedUnitaryElement.lean#L175-L183

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_1c.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RedBasicsPf
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodAtReductionConjugatedUnitaryElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.RedFrame
open Formalism.L2.SG.Pf.RowDictPf

theorem GlobalTheory.RedFrame.upperLeftBlock_eq_submatrix_of_rank_eq {κ : Type} [CommRing κ] {n r : ℕ} (hr : r ≤ n) (hn : n ≤ r) (g : GL (Fin n) κ) :
    ((upperLeftBlock hr g : GL (Fin r) κ) : Matrix (Fin r) (Fin r) κ) =
      (g : Matrix (Fin n) (Fin n) κ).submatrix (Fin.castLE hr) (Fin.castLE hr) := by sorry
