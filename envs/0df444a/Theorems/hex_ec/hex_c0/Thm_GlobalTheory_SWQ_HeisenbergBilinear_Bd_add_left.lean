-- Prove2me | Theorems.hex_ec.hex_c0.Thm_GlobalTheory_SWQ_HeisenbergBilinear_Bd_add_left
-- name    : GlobalTheory.SWQ.HeisenbergBilinear.Bd_add_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:45:20.677386+00:00
-- url     : https://prove2.me/theorems/ecc09551-c8e8-59be-89ad-38618c6cd08a
-- title:
--   Heisenberg Bilinear: Bd add left
-- statement:
--   The Heisenberg Bilinear construction uses the Bd add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HalfMulTwoAF.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HalfMulTwoAF.lean#L24-L26

import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_5f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HalfMulTwoAF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SWQ
variable {F : Type} [Field F] {N : ℕ}
open GlobalTheory.SWQ.HeisenbergBilinear
variable {R : Type} [CommRing R] [Algebra F R] (a : Fin N → F)

theorem GlobalTheory.SWQ.HeisenbergBilinear.Bd_add_left (u u' x : Fin N → R) : Bd R a (u + u') x = Bd R a u x + Bd R a u' x := by sorry
