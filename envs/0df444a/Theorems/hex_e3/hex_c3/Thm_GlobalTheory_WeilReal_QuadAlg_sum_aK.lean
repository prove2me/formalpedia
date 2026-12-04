-- Prove2me | Theorems.hex_e3.hex_c3.Thm_GlobalTheory_WeilReal_QuadAlg_sum_aK
-- name    : GlobalTheory.WeilReal.QuadAlg.sum_aK
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:57:50.983073+00:00
-- url     : https://prove2.me/theorems/e3c3eb63-ff69-53bf-ba2e-46007ecd100c
-- title:
--   Quad Alg: sum a K
-- statement:
--   The Quad Alg construction uses the sum a K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PderivComm.lean#L428-L445
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PderivComm.lean#L428-L445

import Mathlib
import Definitions.hex_f1.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilFull
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RaisingLoweringOperators
import Definitions.hex_28.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PderivComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeilReal GlobalTheory.WeilReal.QuadAlg
open Matrix MvPolynomial
open scoped ComplexConjugate
open Formalism.BasicNotions Formalism.IndefR.Datum Formalism.IndefR.Fock.Sk GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
variable {m n : ℕ}
variable {D : D7} (τ : D.what₂.Tau) {sS BS XS GS : Matrix (Fin n) (Fin n) ℂ} {sT BT XT GT : Matrix (Fin m) (Fin m) ℂ}
  (pS pT : ℕ)

theorem GlobalTheory.WeilReal.QuadAlg.sum_aK {R : Type} [CommRing R] (c : ℂ →+* R) (X : Matrix (Fin n) (Fin n) ℂ) (Y : Matrix (Fin m) (Fin m) ℂ)
    (T : Fin m × Fin n → Fin m × Fin n → R) :
    ∑ k, ∑ l, c (aK X Y k l) * T k l =
      ∑ i, ∑ l, ∑ j, c (Y i l) * T (i, j) (l, j) - ∑ j, ∑ k, ∑ i, c (X k j) * T (i, j) (i, k) := by sorry
