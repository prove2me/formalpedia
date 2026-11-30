-- Prove2me | Theorems.hex_fd.hex_c8.Thm_GlobalTheory_SnMass_FrameDual_natAbs_discr_sq
-- name    : GlobalTheory.SnMass.FrameDual.natAbs_discr_sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:20:59.191897+00:00
-- url     : https://prove2.me/theorems/fdc84ef0-bf1d-502e-9fcf-84ef61aed768
-- title:
--   Frame Dual: nat Abs discr sq
-- statement:
--   The Frame Dual construction uses the nat Abs discr sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameDualTupleIdealsCastAdd.lean#L82-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameDualTupleIdealsCastAdd.lean#L82-L90

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.FrameDual
variable {E : Type} [Field E] [NumberField E]
variable {F : Type} [Field F] [NumberField F] [Algebra F E]

theorem GlobalTheory.SnMass.FrameDual.natAbs_discr_sq (h2 : Module.finrank F E = 2) [Algebra.FormallyUnramified (𝓞 F) (𝓞 E)] :
    (discr E).natAbs = (discr F).natAbs ^ 2 := by sorry
