-- Prove2me | Theorems.hex_e3.hex_15.Thm_P2M_PositivityTheory_SiegelWeilFormula_KAway_sigma_sigma__da27f75eff40
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KAway_sigma_sigma__da27f75eff40
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:57:02.411477+00:00
-- url     : https://prove2.me/theorems/e31587ca-84a7-5f28-aafe-d22e22e7891f
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KAway sigma sigma  da27f75eff40: P2 M Positivity Theory Siegel Weil Formula KAway sigma sigma  da27f75eff40
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KAway sigma sigma  da27f75eff40 construction uses the P2 M Positivity Theory Siegel Weil Formula KAway sigma sigma  da27f75eff40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AwayActions/SigmaSigma.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AwayActions/SigmaSigma.lean#L36-L39

import Definitions.hex_b0.hex_fd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdDecomp
import Mathlib
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocF
import Definitions.hex_57.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemClosureHeckeSplitCongruenceOfFinPartOne
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumTwistByHeckeCharactersTrivialBase
import Definitions.hex_5b.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstIdele
import Definitions.hex_68.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_SigmaSigma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KAway
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_KAway_sigma_sigma__da27f75eff40 (hcm : IsCMExt F E σ) (a : E) : σ (σ a) = a := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KAway».«sigma_sigma'» := P2M_PositivityTheory_SiegelWeilFormula_KAway_sigma_sigma__da27f75eff40
