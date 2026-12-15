-- Prove2me | Theorems.hex_db.hex_92.Thm_GlobalTheory_TorusRM_DiagFrame_herm_smul_nat
-- name    : GlobalTheory.TorusRM.DiagFrame.herm_smul_nat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:34:19.317977+00:00
-- url     : https://prove2.me/theorems/db92b5c9-1ba4-5e8c-a66a-e4ce4736c298
-- title:
--   Diag Frame: herm smul nat
-- statement:
--   The Diag Frame construction uses the herm smul nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsFactorAHLamDiag.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsFactorAHLamDiag.lean#L45-L50

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_fa.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DifferentiableOnProdOfForall
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueThetaCharAtPoint
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_RiemannFormBijectiveOfWeilNondeg
import Definitions.hex_c6.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFactorAHLamDiag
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusRM GlobalTheory.TorusRM.DiagFrame
variable {A : Over (Sp ℂ)} [GrpObj A] [IsCommMonObj A]

theorem GlobalTheory.TorusRM.DiagFrame.herm_smul_nat {g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ) (c : ℕ) (z l : Fin g → ℂ) :
    ((c : ℂ) • z) ⬝ᵥ Hm.mulVec (star ((c : ℂ) • l)) = (c : ℂ) ^ 2 * (z ⬝ᵥ Hm.mulVec (star l)) := by sorry
