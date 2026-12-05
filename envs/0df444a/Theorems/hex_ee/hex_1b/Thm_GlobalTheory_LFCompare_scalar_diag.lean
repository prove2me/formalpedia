-- Prove2me | Theorems.hex_ee.hex_1b.Thm_GlobalTheory_LFCompare_scalar_diag
-- name    : GlobalTheory.LFCompare.scalar_diag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:17:31.776163+00:00
-- url     : https://prove2.me/theorems/ee1b1969-c6b9-5c37-9afd-b486acfad5f7
-- title:
--   LFCompare: scalar diag
-- statement:
--   The LFCompare construction uses the scalar diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIoLFRecIff.lean#L478-L506
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIoLFRecIff.lean#L478-L506

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CoefficientSpaceWeights
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_8d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqZeroOfMul
import Definitions.hex_da.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIoLFRecIff
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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
open GlobalTheory GlobalTheory.LFCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField MvPolynomial Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.CoefficientSpaceWeights
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {l : Level H} {Dw : Datum H} {c : Coeff l}
  {a : (E →+* ℂ) × ℕ → ℕ} {Ix : Type} [Fintype Ix]
variable {lam : Ix → DomWeight n} {io : VVc c lam →ₗ[c.F] MvPolynomial (LtN Dw n) c.F} {hw : VVc c lam}
  {cga : Matrix (Fin n) (Fin n) E → c.F} {nab0 : Submodule (𝓞 c.F) (VVc c lam)}

theorem GlobalTheory.LFCompare.scalar_diag (e : Ix ≃ Psi H) (ha : IsPartFam Dw a) (d : Psi H → ℤ) (hok : hwOK c lam hw)
    (h : IoLF (Dw := Dw) c a io (rhoM c (fun x => embF c (e x).1) lam) cga nab0 hw (pG (Dw := Dw) c a n))
    {t : Fin n → E} (ht : ∀ i, star (t i) * t i = 1) :
    cga (Matrix.diagonal t) = vacChar c n d (Matrix.diagonal t) *
      ∏ x, ∏ i, embF c (e x).1 (t i) ^ ((lamP Dw n ha d (e x)).w i - (lam x).w i) := by sorry
