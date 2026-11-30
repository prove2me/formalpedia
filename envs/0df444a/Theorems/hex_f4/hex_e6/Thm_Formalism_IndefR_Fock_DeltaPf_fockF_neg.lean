-- Prove2me | Theorems.hex_f4.hex_e6.Thm_Formalism_IndefR_Fock_DeltaPf_fockF_neg
-- name    : Formalism.IndefR.Fock.DeltaPf.fockF_neg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:21:14.049526+00:00
-- url     : https://prove2.me/theorems/f4e6e7d6-897f-599b-8091-baeeb293ae9a
-- title:
--   Delta Pf: fock F neg
-- statement:
--   The Delta Pf construction uses the fock F neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L30-L32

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

theorem Formalism.IndefR.Fock.DeltaPf.fockF_neg {σ : Type*} (f : MvPolynomial σ ℂ) : fockF (-f) (-f) = fockF f f := by sorry
