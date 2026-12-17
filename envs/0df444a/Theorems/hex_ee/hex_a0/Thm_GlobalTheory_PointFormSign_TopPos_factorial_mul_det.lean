-- Prove2me | Theorems.hex_ee.hex_a0.Thm_GlobalTheory_PointFormSign_TopPos_factorial_mul_det
-- name    : GlobalTheory.PointFormSign.TopPos.factorial_mul_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:21:28.923306+00:00
-- url     : https://prove2.me/theorems/eea0c33c-8764-5747-b14a-000decf247d0
-- title:
--   Top Pos: factorial mul det
-- statement:
--   The Top Pos construction uses the factorial mul det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffProdDetHermitianSquarePowNonne.lean#L60-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffProdDetHermitianSquarePowNonne.lean#L60-L79

import Mathlib
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegSqZero
import Definitions.hex_df.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffLinearSubstEqAbsDetSqMul
import Definitions.hex_d9.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffProdDetHermitianSquarePowNonne
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open Matrix MvPolynomial GlobalTheory.GoodMetric GlobalTheory.HermFrame GlobalTheory.PointFormSign
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexOrder Topology
open GlobalTheory GlobalTheory.PointFormSign GlobalTheory.PointFormSign.TopPos
open GlobalTheory.GoodMetric.LinSubst
variable {n : ℕ}

theorem GlobalTheory.PointFormSign.TopPos.factorial_mul_det {R : Type} [CommRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    (m.factorial : R) * M.det = ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) * ∏ i, M (σ i) (τ i) := by sorry
