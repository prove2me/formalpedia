-- Prove2me | Theorems.hex_ff.hex_2f.Thm_Formalism_IndefR_PHeisTh_trace_tmul
-- name    : Formalism.IndefR.PHeisTh.trace_tmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:56:50.638093+00:00
-- url     : https://prove2.me/theorems/ff2f5d39-db70-5494-8d5b-cc8e55221091
-- title:
--   PHeis Th: trace tmul
-- statement:
--   The PHeis Th construction uses the trace tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PHeisThA.lean#L43-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PHeisThA.lean#L43-L54

import Definitions.hex_c3.hex_0f.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisThP
import Definitions.hex_6d.hex_17.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisThA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis
  IsDedekindDomain NumberField Formalism.IndefR.PHeisFC
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.PHeisTh
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]

theorem Formalism.IndefR.PHeisTh.trace_tmul (e : E) :
    Algebra.trace (AF F) (AF F ⊗[F] E) ((1 : AF F) ⊗ₜ[F] e) = algebraMap F (AF F) (Algebra.trace F E e) := by sorry
