-- Prove2me | Theorems.hex_df.hex_b9.Thm_GlobalTheory_SeeConjChar_AtConj_resT_sum
-- name    : GlobalTheory.SeeConjChar.AtConj.resT_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:28:23.812778+00:00
-- url     : https://prove2.me/theorems/dfb9979e-b131-5177-8159-42af24a27bf0
-- title:
--   At Conj: res T sum
-- statement:
--   The At Conj construction uses the res T sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ResidueConjugatePlaceCharacterArgumentSignedSum.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ResidueConjugatePlaceCharacterArgumentSignedSum.lean#L39-L47

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c2.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CPAsIdeal
import Definitions.hex_74.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemDeeperLevelIffReductionsSymmetricUnipotentStatement
import Definitions.hex_6b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairTable
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Definitions.hex_f4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueConjugatePlaceHermitianFormAdjointStatement
import Definitions.hex_15.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueOtherInstanceFormFrameStabilizerMulVecStatement
import Definitions.hex_62.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueOtherInstanceFormFlagPairingEqSignedDeltaStatement
import Definitions.hex_fe.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OtherInstanceFormFlagPairingIntegralOnFrameLattiStatement
import Definitions.hex_40.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueConjugatePlaceHermitianDualBasisStabiliseStatement
import Definitions.hex_91.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateResidueFlagTermsReindexSymmetricEdgeStatement
import Definitions.hex_83.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueConjugatePlaceCharacterArgumentSignedSum
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open GlobalTheory.SeeConjRead
noncomputable section
open GlobalTheory GlobalTheory.SeeConjChar GlobalTheory.SeeConjChar.AtConj

theorem GlobalTheory.SeeConjChar.AtConj.resT_sum {D : D7} (PP : Pl D.host.E) {ι : Type} [Fintype ι] (f : ι → EAf D)
    (hf : ∀ i, f i ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) : resT PP (∑ i, f i) = ∑ i, resT PP (f i) := by sorry
