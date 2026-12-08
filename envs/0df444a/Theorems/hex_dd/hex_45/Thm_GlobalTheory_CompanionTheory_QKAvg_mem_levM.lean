-- Prove2me | Theorems.hex_dd.hex_45.Thm_GlobalTheory_CompanionTheory_QKAvg_mem_levM
-- name    : GlobalTheory.CompanionTheory.QKAvg.mem_levM
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:47:24.719614+00:00
-- url     : https://prove2.me/theorems/dd45e36a-28b9-5270-99fc-5561d45d3949
-- title:
--   QKAvg: mem lev M
-- statement:
--   The QKAvg construction uses the mem lev M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRadNMulLevM.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRadNMulLevM.lean#L53-L54

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_4e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GodementSectionInvariantConvergent
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_76.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRadNMulLevM
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QKAvg
variable {D : D7} {B W : HSp D} {t : ℕ} (d : HypDec B W t)

theorem GlobalTheory.CompanionTheory.QKAvg.mem_levM {q : GlobalTheory.RegSW.stab d} :
    q ∈ levM d ↔ ∃ (g : GA D W) (a : GL (Fin t) (AE D)), (q : GA D B) = d.emb0 g * d.levi a := by sorry
