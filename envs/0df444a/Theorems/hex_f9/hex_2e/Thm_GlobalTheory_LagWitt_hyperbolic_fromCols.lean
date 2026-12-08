-- Prove2me | Theorems.hex_f9.hex_2e.Thm_GlobalTheory_LagWitt_hyperbolic_fromCols
-- name    : GlobalTheory.LagWitt.hyperbolic_fromCols
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T22:07:07.767473+00:00
-- url     : https://prove2.me/theorems/f92e4410-f323-5a98-b405-e2ea64254a2b
-- title:
--   Lag Witt: hyperbolic from Cols
-- statement:
--   The Lag Witt construction uses the hyperbolic from Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRationalUnitaryDoubledLagrangianFrameWitt.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRationalUnitaryDoubledLagrangianFrameWitt.lean#L65-L70

import Mathlib
import Definitions.hex_b3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameOfFst
import Definitions.hex_25.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalUnitaryDoubledLagrangianFrameWitt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open GlobalTheory.RawLift GlobalTheory.SWLagTerms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LagWitt
open Matrix Formalism.UG
variable {K : Type} [Field K] (σ : K →+* K)

theorem GlobalTheory.LagWitt.hyperbolic_fromCols (hσ : ∀ x, σ (σ x) = x) {ι : Type} [Fintype ι] [DecidableEq ι]
    (J : Matrix (ι ⊕ ι) (ι ⊕ ι) K) (hJ : cT σ J = J) (Z Z' : Matrix (ι ⊕ ι) ι K) (h : cT σ Z * J * Z = 0)
    (a : cT σ Z * J * Z' = 1) (b : cT σ Z' * J * Z' = 0) :
    cT σ (fromCols Z Z') * J * fromCols Z Z' = fromBlocks 0 1 1 0 := by sorry
