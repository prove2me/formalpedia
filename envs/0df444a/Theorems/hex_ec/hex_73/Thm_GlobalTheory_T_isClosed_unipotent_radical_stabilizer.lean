-- Prove2me | Theorems.hex_ec.hex_73.Thm_GlobalTheory_T_isClosed_unipotent_radical_stabilizer
-- name    : GlobalTheory.T.isClosed_unipotent_radical_stabilizer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:59:21.958067+00:00
-- url     : https://prove2.me/theorems/ec738882-2088-50cc-9752-e541dac9c007
-- title:
--   T: is Closed unipotent radical stabilizer
-- statement:
--   The T construction uses the is Closed unipotent radical stabilizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsClosedUnipotentRadicalStabilizerStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsClosedUnipotentRadicalStabilizerStatement.lean#L11-L12

import Mathlib
import Definitions.hex_55.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClosedUnipotentRadicalStabilizer
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_76.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRadNMulLevM
import Definitions.hex_15.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClosedUnipotentRadicalStabilizerStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.CompanionTheory.QKAvg
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isClosed_unipotent_radical_stabilizer : ∀ (D : D7) (B W : HSp D) (t : ℕ) (d : HypDec B W t), IsClosed (radN d : Set (GlobalTheory.RegSW.stab d)) := by sorry
