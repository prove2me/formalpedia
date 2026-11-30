-- Prove2me | Theorems.hex_f6.hex_d8.Thm_GlobalTheory_ClassFin_RatClosure_exists_poly_of_dual
-- name    : GlobalTheory.ClassFin.RatClosure.exists_poly_of_dual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:36:53.029798+00:00
-- url     : https://prove2.me/theorems/f6d816f7-b9ac-456a-90a8-fdd1e101d028
-- title:
--   Rat Closure: exists poly of dual
-- statement:
--   The Rat Closure construction uses the exists poly of dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/RatZariskiClosureOfAutStableSLGroup.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/RatZariskiClosureOfAutStableSLGroup.lean#L29-L37

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_05.hex_48.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EvalComplexPolyEqZeroOnRatZariskiClosureStatement
import Definitions.hex_b3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatZariskiClosurePointsIsGroupStatement
import Definitions.hex_b6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatZariskiClosureOfAutStableSLGroup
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
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.RatClosure
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.ClassFin.RatClosure.exists_poly_of_dual (φ : Module.Dual ℂ (Matrix ι ι ℂ)) :
    ∃ f : MvPolynomial (ι × ι) ℂ, ∀ g, evC f g = φ g := by sorry
