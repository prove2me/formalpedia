-- Prove2me | Theorems.hex_f3.hex_91.Thm_GlobalTheory_PsiFinAlgebraic_isAlgebraic_psi_fin
-- name    : GlobalTheory.PsiFinAlgebraic.isAlgebraic_psi_fin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:25:14.130719+00:00
-- url     : https://prove2.me/theorems/f39176bb-0b1f-5e2b-86e6-2b3a8b5406a5
-- title:
--   Psi Fin Algebraic: is Algebraic psi fin
-- statement:
--   The Psi Fin Algebraic construction uses the is Algebraic psi fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsAlgebraicStdCharHalfSymplecticRealPartZero.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsAlgebraicStdCharHalfSymplecticRealPartZero.lean#L22-L27

import Mathlib
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdempotentAdelesAndSmallAdelicMatrices
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAlgebraicStdCharHalfSymplecticRealPartZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PsiFinAlgebraic

theorem GlobalTheory.PsiFinAlgebraic.isAlgebraic_psi_fin {F : Type} [Field F] [NumberField F] {ψ : AddChar (AF F) ℂ} (hψ : IsCharAF F ψ)
    (y : Af F) : IsAlgebraic ℚ (ψ (pairA F 0 y)) := by sorry
