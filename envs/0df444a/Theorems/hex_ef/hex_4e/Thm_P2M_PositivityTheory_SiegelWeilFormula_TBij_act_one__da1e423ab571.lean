-- Prove2me | Theorems.hex_ef.hex_4e.Thm_P2M_PositivityTheory_SiegelWeilFormula_TBij_act_one__da1e423ab571
-- name    : P2M_PositivityTheory_SiegelWeilFormula_TBij_act_one__da1e423ab571
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-11T05:09:49.634533+00:00
-- url     : https://prove2.me/theorems/ef4e7635-e21a-592f-b684-5e26374f51e6
-- title:
--   P2 M Positivity Theory Siegel Weil Formula TBij act one  da1e423ab571: P2 M Positivity Theory Siegel Weil Formula TBij act one  da1e423ab571
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula TBij act one  da1e423ab571 construction uses the P2 M Positivity Theory Siegel Weil Formula TBij act one  da1e423ab571 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaBijections/JjMulJj.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaBijections/JjMulJj.lean#L32-L34

import Definitions.hex_91.hex_c4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_SymplecticFormCoordinates
import Definitions.hex_bc.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_IsOpAdm
import Definitions.hex_b6.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterInvariantAdelicFormEqMulEvalZeroStatement
import Definitions.hex_6a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzThetaDistributionSumNeZero
import Definitions.hex_01.hex_6e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_JjMulJj
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_bd.hex_50.Thm_P2M_ReciprocityTheory_ChartRestriction_G_I2_act_one__0e1c20d5757a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.RatWeilOp
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.TBij
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

theorem P2M_PositivityTheory_SiegelWeilFormula_TBij_act_one__da1e423ab571 {R κ : Type} [CommRing R] [Fintype κ] [DecidableEq κ] (w : (κ → R) × (κ → R)) :
    act (1 : Matrix (κ ⊕ κ) (κ ⊕ κ) R) w = w := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«TBij».«act_one'» := P2M_PositivityTheory_SiegelWeilFormula_TBij_act_one__da1e423ab571
