-- Prove2me | Theorems.hex_f5.hex_bf.Thm_Formalism_IndefR_Fock_DeltaPf_fockF_mul_of_disjoint
-- name    : Formalism.IndefR.Fock.DeltaPf.fockF_mul_of_disjoint
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:42:55.171293+00:00
-- url     : https://prove2.me/theorems/f5bf48e2-4441-49a4-b2ff-2ae60f074b35
-- title:
--   Delta Pf: fock F mul of disjoint
-- statement:
--   The Delta Pf construction uses the fock F mul of disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L83-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L83-L138

import Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
import Definitions.hex_f7.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HookBound
import Definitions.hex_2d.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DeltaPf
open Formalism.REAL

theorem Formalism.IndefR.Fock.DeltaPf.fockF_mul_of_disjoint {σ : Type*} {A B : Set σ} (hAB : Disjoint A B) {P Q : MvPolynomial σ ℂ}
    (hP : P ∈ supported ℂ A) (hQ : Q ∈ supported ℂ B) :
    fockF (P * Q) (P * Q) = fockF P P * fockF Q Q := by sorry
