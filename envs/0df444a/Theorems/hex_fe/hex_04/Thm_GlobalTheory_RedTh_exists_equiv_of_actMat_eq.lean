-- Prove2me | Theorems.hex_fe.hex_04.Thm_GlobalTheory_RedTh_exists_equiv_of_actMat_eq
-- name    : GlobalTheory.RedTh.exists_equiv_of_actMat_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:55:47.275731+00:00
-- url     : https://prove2.me/theorems/fe04d777-d09e-5ed3-9349-2a3a57894061
-- title:
--   Red Th: exists equiv of act Mat eq
-- statement:
--   The Red Th construction uses the exists equiv of act Mat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasPolyhedralCoverBalancedFormsCMField.lean#L42-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasPolyhedralCoverBalancedFormsCMField.lean#L42-L60

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_6d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPosDefBalancedRealFormCmFieldStatement
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelGramMemConeIntegerSquaresStatement
import Definitions.hex_a1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdaptedSiegelBasisBalancedFormsStatement
import Definitions.hex_9d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteBalancedCmIntegersActionsSiegelReducedStatement
import Definitions.hex_aa.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPolyhedralCoverBalancedFormsCMField
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.RedTh
variable {O X : Type} [CommRing O] [AddCommGroup X] [Module O X]

theorem GlobalTheory.RedTh.exists_equiv_of_actMat_eq {n : ℕ} (b b' : Module.Basis (Fin n) ℤ X)
    (h : (actMat b : O →+* _) = actMat b') : ∃ e : X ≃ₗ[O] X, ∀ i, e (b i) = b' i := by sorry
