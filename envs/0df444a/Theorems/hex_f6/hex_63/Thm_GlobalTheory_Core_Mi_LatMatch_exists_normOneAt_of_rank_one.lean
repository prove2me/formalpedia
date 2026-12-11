-- Prove2me | Theorems.hex_f6.hex_63.Thm_GlobalTheory_Core_Mi_LatMatch_exists_normOneAt_of_rank_one
-- name    : GlobalTheory.Core.Mi.LatMatch.exists_normOneAt_of_rank_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T22:25:25.838832+00:00
-- url     : https://prove2.me/theorems/f6635541-c83f-5923-84bc-8e3770e5ceba
-- title:
--   Lat Match: exists norm One At of rank one
-- statement:
--   The Lat Match construction uses the exists norm One At of rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsNormOneIdeleOfSupportedRankOneUnitary.lean#L12-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsNormOneIdeleOfSupportedRankOneUnitary.lean#L12-L49

import Definitions.hex_6f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneAtOne
import Definitions.hex_cf.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNormOneIdeleOfSupportedRankOneUnitary
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (latV Moves MonoAt OrthAt PrimAt idAt intAt grpAt colMul Lat SplitPt GoodBF GluedCore IsSumFrame)
open GlobalTheory.SeeSaw (idV dI FI)
open ValuativeRel
open GlobalTheory.Core.Mi.LatMatch
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Mi GlobalTheory.Core.Mi.LatMatch

theorem GlobalTheory.Core.Mi.LatMatch.exists_normOneAt_of_rank_one (D : D7) (L : HSp D) (v : GlobalTheory.FinPl.Pl D) (γ : GA D L) (hr : L.rank = 1)
    (hγ : γ ∈ grpAt L (· = v)) :
    ∃ c : AE D, NormOneAt v c ∧ NormOneAt v (cA D c) ∧
      Formalism.L2.Theta.mt L γ = c • (1 : Matrix (Fin L.rank) (Fin L.rank) (AE D)) := by sorry
