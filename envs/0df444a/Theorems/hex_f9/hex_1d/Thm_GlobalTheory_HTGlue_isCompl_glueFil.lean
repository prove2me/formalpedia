-- Prove2me | Theorems.hex_f9.hex_1d.Thm_GlobalTheory_HTGlue_isCompl_glueFil
-- name    : GlobalTheory.HTGlue.isCompl_glueFil
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:58:09.891458+00:00
-- url     : https://prove2.me/theorems/f91da5f3-d5e8-52c0-a000-e87fb2fcb3a8
-- title:
--   HTGlue: is Compl glue Fil
-- statement:
--   The HTGlue construction uses the is Compl glue Fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystalGluedHodgeGraphFiltrationHasComplement.lean#L131-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystalGluedHodgeGraphFiltrationHasComplement.lean#L131-L162

import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_5e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArtinianRingTsze
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_31.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalGluedHodgeGraphFiltrationHasComplement
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.HTGlue
variable {k : Type} [Field k] {d : ℕ}

theorem GlobalTheory.HTGlue.isCompl_glueFil (A₀ : Over (Sp k)) [GrpObj A₀] (hA : IsAbelianScheme A₀)
    (f : Fin d → (HdR A₀ →ₗ[k] HdR A₀)) (M₀ : Submodule k (HdR A₀)) (hM : IsCompl (Fil A₀) M₀) :
    IsCompl (glueFil A₀ f) (constSub (d := d) A₀ M₀) := by sorry
