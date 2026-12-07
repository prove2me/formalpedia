-- Prove2me | Theorems.hex_e6.hex_ac.Thm_GlobalTheory_MiTop_FirstVec_zero_tidy
-- name    : GlobalTheory.MiTop.FirstVec.zero_tidy
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T20:54:17.409663+00:00
-- url     : https://prove2.me/theorems/e6ac9a49-ecef-51e1-9d85-6d475e3f0fb9
-- title:
--   First Vec: zero tidy
-- statement:
--   The First Vec construction uses the zero tidy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecSingleAt.lean#L94-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecSingleAt.lean#L94-L94

import Mathlib
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_f9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecSingleAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.FirstVec
variable {R : Type} [CommRing R] {ρ : ℕ}

theorem GlobalTheory.MiTop.FirstVec.zero_tidy (a : R) (l : Fin ρ → R) : 0 + a + l ⬝ᵥ 0 = a := by sorry
