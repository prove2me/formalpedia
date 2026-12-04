-- Prove2me | Theorems.hex_f3.hex_8f.Thm_Formalism_IndefR_Fock_Der_adX_sum
-- name    : Formalism.IndefR.Fock.Der.adX_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:30:43.773413+00:00
-- url     : https://prove2.me/theorems/f38fc4ab-1289-5f99-8227-2fa0f7b8af9a
-- title:
--   Der: ad X sum
-- statement:
--   The Der construction uses the ad X sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L731-L736
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L731-L736

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Der
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m n : ℕ}

theorem Formalism.IndefR.Fock.Der.adX_sum {β : Type} (XS : Matrix (Fin n) (Fin n) ℂ) (XT : Matrix (Fin m) (Fin m) ℂ) (s : Finset β)
    (z : β → Matrix (Fin m) (Fin n) ℂ) : adX XS XT (∑ b ∈ s, z b) = ∑ b ∈ s, adX XS XT (z b) := by sorry
