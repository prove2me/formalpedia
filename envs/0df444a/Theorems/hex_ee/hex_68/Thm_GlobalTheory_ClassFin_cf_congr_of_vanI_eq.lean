-- Prove2me | Theorems.hex_ee.hex_68.Thm_GlobalTheory_ClassFin_cf_congr_of_vanI_eq
-- name    : GlobalTheory.ClassFin.cf_congr_of_vanI_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:48:10.278941+00:00
-- url     : https://prove2.me/theorems/ee68ccb7-10be-5bf5-9541-6a24d66282c4
-- title:
--   Class Fin: cf congr of van I eq
-- statement:
--   The Class Fin construction uses the cf congr of van I eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/FiniteAdelicDoubleCosetsOfRationalSLSubgroup.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/FiniteAdelicDoubleCosetsOfRationalSLSubgroup.lean#L14-L21

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_8e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatZariskiClosureOfAutStableSLGroupStatement
import Definitions.hex_a2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatIdempotentBlockDiagPartKillsSpanStatement
import Definitions.hex_b4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAutStableSLMatrixGroupImageBlockDiagPartStatement
import Definitions.hex_a2.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinrankSpanBlockDiagPartImageLtStatement
import Definitions.hex_67.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasFiniteAdelicDoubleCosetsOfBlockDiagPartImageStatement
import Definitions.hex_ef.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ClassFinitenessCompletelyReducibleStatement
import Definitions.hex_3b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteAdelicDoubleCosetsOfRationalSLSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.cf_congr_of_vanI_eq {ι : Type} [Fintype ι] [DecidableEq ι] {Γ Δ : Set (Matrix ι ι ℂ)}
    (h : vanI Γ = vanI Δ) (R : Type) [CommRing R] [Algebra ℚ R] (R₀ : Subring R) :
    CF Γ R R₀ ↔ CF Δ R R₀ := by sorry
