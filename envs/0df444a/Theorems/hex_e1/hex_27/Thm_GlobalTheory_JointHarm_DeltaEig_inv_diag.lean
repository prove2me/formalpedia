-- Prove2me | Theorems.hex_e1.hex_27.Thm_GlobalTheory_JointHarm_DeltaEig_inv_diag
-- name    : GlobalTheory.JointHarm.DeltaEig.inv_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:46:22.151074+00:00
-- url     : https://prove2.me/theorems/e127eeb4-606a-5816-bc70-3b05053e60ce
-- title:
--   Delta Eig: inv diag
-- statement:
--   The Delta Eig construction uses the inv diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FsubMinorMinus.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FsubMinorMinus.lean#L49-L57

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.DeltaEig

theorem GlobalTheory.JointHarm.DeltaEig.inv_diag {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (hM : IsUnit M) (w : Fin m → ℤ)
    (hw : Function.Injective w) (h : ∀ a b, M a b ≠ 0 → w a ≤ w b) (a : Fin m) : M⁻¹ a a * M a a = 1 := by sorry
