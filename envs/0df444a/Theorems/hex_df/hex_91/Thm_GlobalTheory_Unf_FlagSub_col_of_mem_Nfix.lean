-- Prove2me | Theorems.hex_df.hex_91.Thm_GlobalTheory_Unf_FlagSub_col_of_mem_Nfix
-- name    : GlobalTheory.Unf.FlagSub.col_of_mem_Nfix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:09:53.339857+00:00
-- url     : https://prove2.me/theorems/df917253-bce2-53a7-9629-a40e29b6809b
-- title:
--   Flag Sub: col of mem Nfix
-- statement:
--   The Flag Sub construction uses the col of mem Nfix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagSubgroupsClosedNormalCocompact.lean#L332-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagSubgroupsClosedNormalCocompact.lean#L332-L341

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_01.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagSubgroupsClosedNormalCocompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FlagSub
variable {D : D7} {V V₀ : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ)
variable {D : D7} {V V₀ : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ)
attribute [local instance] GlobalTheory.Unf.FlagSub.topRingAE
attribute [local instance] GlobalTheory.Unf.FlagSub.t2AE
attribute [local instance] GlobalTheory.Unf.FlagSub.topAddAE
attribute [local instance] GlobalTheory.Unf.FlagSub.contSubVec
attribute [local instance] GlobalTheory.Unf.FlagSub.contSubMx
attribute [local instance] GlobalTheory.Unf.FlagSub.t2Mx
attribute [local instance] GlobalTheory.Unf.FlagSub.topGrpGA

theorem GlobalTheory.Unf.FlagSub.col_of_mem_Nfix (j : Fin ρ) {u : GL (Fin ρ) (AE D)} {b : Mx D ρ V₀.rank} {c : skewA D ρ}
    (h : d.levi u * (d.nB b * d.nC c) ∈ Nfix d j) :
    ∀ l : Fin ρ, l ≤ j → ∀ s : Fin ρ, u.1 s l = (1 : Matrix (Fin ρ) (Fin ρ) (AE D)) s l := by sorry
