-- Prove2me | Theorems.hex_fc.hex_3a.Thm_GlobalTheory_SWLink_Sieg_mulVec_upper
-- name    : GlobalTheory.SWLink.Sieg.mulVec_upper
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:21:44.540346+00:00
-- url     : https://prove2.me/theorems/fc3aa064-c11d-5920-9f59-97aa3e3efe5e
-- title:
--   Sieg: mul Vec upper
-- statement:
--   The Sieg construction uses the mul Vec upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelParabolicChartLeviBlock.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelParabolicChartLeviBlock.lean#L49-L56

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_fb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelParabolicChartLeviBlock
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
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SWLink
open GlobalTheory GlobalTheory.SWLink GlobalTheory.SWLink.Sieg

theorem GlobalTheory.SWLink.Sieg.mulVec_upper {R : Type} [CommRing R] {n : ℕ} {N : Matrix (Fin (n + n)) (Fin (n + n)) R} (hN : blkC N = 0)
    (x : Fin (n + n) → R) (hx : ∀ i : Fin n, x (finSumFinEquiv (Sum.inr i : Fin n ⊕ Fin n)) = 0) (i : Fin n) :
    (N *ᵥ x) (finSumFinEquiv (Sum.inr i : Fin n ⊕ Fin n)) = 0 := by sorry
