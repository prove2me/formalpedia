-- Prove2me | Theorems.hex_ef.hex_dd.Thm_P2M_GlobalTheory_T_exists_integer_add_conj_eq_one_of_formallyUnramified__1a3864782de1
-- name    : P2M_GlobalTheory_T_exists_integer_add_conj_eq_one_of_formallyUnramified__1a3864782de1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:14.925246+00:00
-- url     : https://prove2.me/theorems/efddd7a2-e5a7-5111-8c3d-dfbc952f77c2
-- title:
--   P2 M Global Theory T exists integer add conj eq one of formally Unramified  1a3864782de1: P2 M Global Theory T exists integer add conj eq one of formally Unramified  1a3864782de1
-- statement:
--   The P2 M Global Theory T exists integer add conj eq one of formally Unramified  1a3864782de1 construction uses the P2 M Global Theory T exists integer add conj eq one of formally Unramified  1a3864782de1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIntegerAddConjEqOneOfFormallyUnramifiedStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIntegerAddConjEqOneOfFormallyUnramifiedStatement.lean#L7-L8

import Mathlib
import Definitions.hex_42.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddConjEqOneOfFormallyUnramified
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddConjEqOneOfFormallyUnramifiedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_integer_add_conj_eq_one_of_formallyUnramified__1a3864782de1 : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → Algebra.FormallyUnramified (𝓞 F) (𝓞 E) → ∃ θ : 𝓞 E, (θ : E) + σ θ = 1 := by sorry

alias «GlobalTheory».«T».«exists_integer_add_conj_eq_one_of_formallyUnramified'» := P2M_GlobalTheory_T_exists_integer_add_conj_eq_one_of_formallyUnramified__1a3864782de1
