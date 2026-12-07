-- Prove2me | Theorems.hex_eb.hex_bd.Thm_GlobalTheory_IwaParab_nilM_neg
-- name    : GlobalTheory.IwaParab.nilM_neg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:02:01.987827+00:00
-- url     : https://prove2.me/theorems/ebbd422b-e9a7-53bb-87ec-a90efe634b62
-- title:
--   Iwa Parab: nil M neg
-- statement:
--   The Iwa Parab construction uses the nil M neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicIwasawaMaximalParabolicFiniteReps.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicIwasawaMaximalParabolicFiniteReps.lean#L31-L32

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_c1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLIwasawaDecompositionStandardParabolic
import Definitions.hex_9e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IwasawaDecompositionFiniteAdelesGL
import Definitions.hex_91.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompactIntegralGLFiniteAdeles
import Definitions.hex_96.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicIwasawaMaximalParabolicFiniteReps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.IwaParab

theorem GlobalTheory.IwaParab.nilM_neg {R : Type} [CommRing R] {a r : ℕ} (x : BlockIx a r → R) : nilM (-x) = -nilM x := by sorry
