-- Prove2me | Theorems.hex_ee.hex_a4.Thm_Formalism_IndefR_Fock_DeltaPf_PmEq_prod
-- name    : Formalism.IndefR.Fock.DeltaPf.PmEq.prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:30:48.31585+00:00
-- url     : https://prove2.me/theorems/eea490ee-172e-491e-bd84-f27fb934d5ef
-- title:
--   Pm Eq: prod
-- statement:
--   The Pm Eq construction uses the prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L175-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L175-L182

import Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
import Definitions.hex_f7.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HookBound
import Definitions.hex_2d.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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

theorem Formalism.IndefR.Fock.DeltaPf.PmEq.prod {ι R : Type*} [CommRing R] (s : Finset ι) (f g : ι → R) (h : ∀ i ∈ s, PmEq (f i) (g i)) :
    PmEq (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by sorry
