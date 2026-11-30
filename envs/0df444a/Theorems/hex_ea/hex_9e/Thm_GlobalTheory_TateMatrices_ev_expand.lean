-- Prove2me | Theorems.hex_ea.hex_9e.Thm_GlobalTheory_TateMatrices_ev_expand
-- name    : GlobalTheory.TateMatrices.ev_expand
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T16:43:24.901474+00:00
-- url     : https://prove2.me/theorems/ea9e2034-1a6b-57d7-a233-a03cee33e4dc
-- title:
--   Tate Matrices: ev expand
-- statement:
--   The Tate Matrices construction uses the ev expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsTateMatricesLink.lean#L61-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsTateMatricesLink.lean#L61-L78

import Mathlib
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_75.hex_83.Def_ReciprocityTheory_DualLattices_CharR
import Definitions.hex_8c.hex_72.Def_ReciprocityTheory_DualLattices_SubMemSpan
import Definitions.hex_ac.hex_67.Def_ReciprocityTheory_DualLattices_ThmAAll
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_db.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsTateMatricesLink
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Matrix ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Be2
noncomputable section
open GlobalTheory
open GlobalTheory.TateMatrices
variable {R₀ : Type} [CommRing R₀] (B : BX R₀) {R : LAlg R₀}

theorem GlobalTheory.TateMatrices.ev_expand {O : LAlg R₀} {g : ℕ} (gb : Module.Basis (Fin g) R₀ B.gg)
    (h : B.gg →ₗ[R₀] (O : Type)) (b : B.gg ⊗[R₀] (O : Type)) :
    B.ev h b = ∑ a, (Module.Basis.baseChange (O : Type) gb).repr
      (TensorProduct.comm R₀ B.gg (O : Type) b) a * h (gb a) := by sorry
