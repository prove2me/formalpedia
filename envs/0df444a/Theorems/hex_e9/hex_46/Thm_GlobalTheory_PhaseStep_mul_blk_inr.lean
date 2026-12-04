-- Prove2me | Theorems.hex_e9.hex_46.Thm_GlobalTheory_PhaseStep_mul_blk_inr
-- name    : GlobalTheory.PhaseStep.mul_blk_inr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:44:22.816274+00:00
-- url     : https://prove2.me/theorems/e9464e5e-8de8-5caf-8b05-eb14db049941
-- title:
--   Phase Step: mul blk inr
-- statement:
--   The Phase Step construction uses the mul blk inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiPhaseAdjacentStepsInvariantVertex.lean#L316-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiPhaseAdjacentStepsInvariantVertex.lean#L316-L318

import Mathlib
import Definitions.hex_6e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationGdetKapAt
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseUnipotentVolumeConjDiagonalEq
import Definitions.hex_49.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiPhaseAdjacentStepsInvariantVertex
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopLevelInv
noncomputable section
open GlobalTheory GlobalTheory.PhaseStep
open GlobalTheory.DiagVol
variable {k : Type} [Field k] {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}

theorem GlobalTheory.PhaseStep.mul_blk_inr {α : Type} (P : Matrix n n k) (M : Matrix α (n ⊕ Fin m) k) (r : α) (j : Fin m) :
    (M * (fromBlocks P 0 0 1 : Matrix (n ⊕ Fin m) (n ⊕ Fin m) k)) r (.inr j) = M r (.inr j) := by sorry
