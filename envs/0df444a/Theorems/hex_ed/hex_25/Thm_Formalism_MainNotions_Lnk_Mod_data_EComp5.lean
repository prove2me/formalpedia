-- Prove2me | Theorems.hex_ed.hex_25.Thm_Formalism_MainNotions_Lnk_Mod_data_EComp5
-- name    : Formalism.MainNotions.Lnk.Mod.data_EComp5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:53:59.448527+00:00
-- url     : https://prove2.me/theorems/ed25a323-7c0f-5175-93df-07085424ade9
-- title:
--   Mod: data EComp5
-- statement:
--   The Mod construction uses the data EComp5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L594-L621
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L594-L621

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ}
open Formalism.MainNotions.Lnk.Mod
variable (M : Mod Fm x) (hx : Fm.x1 < x) (u0 : M.e.A)
variable (N : ℕ) (CH etaB eB : ℝ) (ηv ev : M.e.A → ℝ)
include hx

theorem Formalism.MainNotions.Lnk.Mod.data_EComp5 (C : Consts)
    (h : ∀ u0 : M.e.A, ∀ u, ∀ j ∈ SizeData₂.lifts (Fm.D x (M.pt u0)),
      |(∑ w ∈ (Fm.L x (M.pt u0)).supp, SizeData₂.sz w ((Fm.L x (M.pt u0)).E u j w)) -
        (∑ t : (Fm.D x (M.pt u0)).host.TT, ((Fm.L x (M.pt u0)).aT t : ℝ)) * lgG (Fm.D x (M.pt u0))| ≤
        C.cE * (Fm.L x (M.pt u0)).B0) :
    EComp5 (M.data N CH etaB eB ηv ev) C := by sorry
