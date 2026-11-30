-- Prove2me | Theorems.hex_dd.hex_70.Thm_P2M_Formalism_L2_SG_Pf_Tau_coordV_mul__ca6cbbb5d9f0
-- name    : P2M_Formalism_L2_SG_Pf_Tau_coordV_mul__ca6cbbb5d9f0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:21:30.186661+00:00
-- url     : https://prove2.me/theorems/dd70e172-7022-50e4-8e84-02b981ea6f8f
-- title:
--   P2 M Formalism L2 SG Pf Tau coord V mul  ca6cbbb5d9f0: P2 M Formalism L2 SG Pf Tau coord V mul  ca6cbbb5d9f0
-- statement:
--   The P2 M Formalism L2 SG Pf Tau coord V mul  ca6cbbb5d9f0 construction uses the P2 M Formalism L2 SG Pf Tau coord V mul  ca6cbbb5d9f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/FreeQuotientRank.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/FreeQuotientRank.lean#L28-L30

import Definitions.hex_a3.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_SumNormMulVecSqLe
import Definitions.hex_c5.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_DetGramNonneg
import Definitions.hex_4c.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_FreeQuotientRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix Filter Topology
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Size Formalism.MainNotions.S

theorem P2M_Formalism_L2_SG_Pf_Tau_coordV_mul__ca6cbbb5d9f0 (I : AutInst) (x : I.GA) (y : I.Ginf) (k : I.Gf) (v : InfinitePlace I.F)
    (u : Fin I.n → I.E) : coordV I x v u = uMat (y v) *ᵥ coordV I (x * (y, k)) v u := by sorry

alias «Formalism».«L2».«SG».«Pf».«Tau».«coordV_mul'» := P2M_Formalism_L2_SG_Pf_Tau_coordV_mul__ca6cbbb5d9f0
