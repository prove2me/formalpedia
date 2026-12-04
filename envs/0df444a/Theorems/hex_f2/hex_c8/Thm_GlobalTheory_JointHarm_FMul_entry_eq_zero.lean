-- Prove2me | Theorems.hex_f2.hex_c8.Thm_GlobalTheory_JointHarm_FMul_entry_eq_zero
-- name    : GlobalTheory.JointHarm.FMul.entry_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:46:45.162154+00:00
-- url     : https://prove2.me/theorems/f2c8ac4c-0c82-57b7-991a-1d771a34a9fb
-- title:
--   FMul: entry eq zero
-- statement:
--   The FMul construction uses the entry eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockPolynomialActionOneMulAdjoint.lean#L96-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockPolynomialActionOneMulAdjoint.lean#L96-L102

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.FMul
open MvPolynomial Matrix Formalism.L2.DIV
variable {m n : ℕ}

theorem GlobalTheory.JointHarm.FMul.entry_eq_zero {ε : Fin m → Bool} {k : Matrix (Fin m) (Fin m) ℂ}
    (h : k * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * k) {a i : Fin m} (hai : ε a ≠ ε i) : k a i = 0 := by sorry
