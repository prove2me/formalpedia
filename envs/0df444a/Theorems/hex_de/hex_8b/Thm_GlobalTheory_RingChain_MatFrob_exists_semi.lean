-- Prove2me | Theorems.hex_de.hex_8b.Thm_GlobalTheory_RingChain_MatFrob_exists_semi
-- name    : GlobalTheory.RingChain.MatFrob.exists_semi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:10:55.142491+00:00
-- url     : https://prove2.me/theorems/de8b3bea-12bd-597f-822e-2333585f786e
-- title:
--   Mat Frob: exists semi
-- statement:
--   The Mat Frob construction uses the exists semi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulAdd.lean#L27-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulAdd.lean#L27-L47

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Definitions.hex_86.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulAdd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.RingChain GlobalTheory.PerfdLat GlobalTheory.RingChain.FrobLin Matrix
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.MatFrob
variable {A : Type} [CommRing A] {p : ℕ} {m r m₂ r₂ : ℕ}

theorem GlobalTheory.RingChain.MatFrob.exists_semi [Fact p.Prime] (k : ℕ) {P : Type} [AddCommGroup P] [Module A P] (R : Matrix (Fin m) (Fin r) A)
    (hp : ∀ y : P, (p : A) • y = 0) (v : Fin m → P) (hv : ∀ j, ∑ i, R i j ^ p ^ k • v i = 0) :
    ∃ τ : ((Fin m → A) ⧸ LinearMap.range (Matrix.mulVecLin R)) →+ P,
      ∀ x, τ (Submodule.Quotient.mk x) = ∑ i, x i ^ p ^ k • v i := by sorry
