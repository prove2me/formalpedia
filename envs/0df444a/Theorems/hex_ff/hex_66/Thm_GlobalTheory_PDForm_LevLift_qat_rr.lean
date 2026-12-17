-- Prove2me | Theorems.hex_ff.hex_66.Thm_GlobalTheory_PDForm_LevLift_qat_rr
-- name    : GlobalTheory.PDForm.LevLift.qat_rr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:29:58.569354+00:00
-- url     : https://prove2.me/theorems/ff668a6d-6ad8-509a-8b35-c0ae4ae17ca9
-- title:
--   Lev Lift: qat rr
-- statement:
--   The Lev Lift construction uses the qat rr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineFormsRestrictionAffineLiftBijective.lean#L104-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineFormsRestrictionAffineLiftBijective.lean#L104-L115

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_df.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourTermComplexRestrictionBijectiveCollapseStatement
import Definitions.hex_28.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoproductThickeningAffineLiftPoincareStatement
import Definitions.hex_9c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourTermComplexQuasiIsoAtFormalPropertiesStatement
import Definitions.hex_04.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineFormsRestrictionAffineLiftBijective
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_01.hex_d4.Thm_GlobalTheory_ZH_CrdIso_rr
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_ZM_RepBC_rr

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
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm GlobalTheory.PDForm.LevLift
variable (D : Data) (Λ : Lift D) (n : ℕ)
variable {D n}
variable (h : ∀ U, LevE D.κ D.t D.i (n + 1) (Λ.toE.obj U))

theorem GlobalTheory.PDForm.LevLift.qat_rr (U : AffOp D.X) : (KK D.κ D.t).QAt (rr Λ ((ell Λ h).obj U)) := by sorry
