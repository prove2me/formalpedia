-- Prove2me | Theorems.hex_f1.hex_74.Thm_GlobalTheory_SeeConjReord_rankBlock_val_eq_submatrix_of_le_rank
-- name    : GlobalTheory.SeeConjReord.rankBlock_val_eq_submatrix_of_le_rank
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:47:06.13584+00:00
-- url     : https://prove2.me/theorems/f17470bb-8c75-57dd-b19a-e7143c11ca99
-- title:
--   See Conj Reord: rank Block val eq submatrix of le rank
-- statement:
--   The See Conj Reord construction uses the rank Block val eq submatrix of le rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFrameReorderingLevelData.lean#L121-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFrameReorderingLevelData.lean#L121-L128

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFrameReorderingLevelData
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
noncomputable section
open GlobalTheory GlobalTheory.SeeConjReord
open Matrix Formalism.L2.Herm
variable {D : D7}

theorem GlobalTheory.SeeConjReord.rankBlock_val_eq_submatrix_of_le_rank {κ : Type} [CommRing κ] {n r : ℕ} (hr : r ≤ n) (hn : n ≤ r) (M : GL (Fin n) κ) :
    ((upperLeftBlock hr M : GL (Fin r) κ) : Matrix (Fin r) (Fin r) κ) =
      (M : Matrix (Fin n) (Fin n) κ).submatrix (Fin.castLE hr) (Fin.castLE hr) := by sorry
