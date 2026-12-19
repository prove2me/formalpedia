-- Prove2me | Theorems.hex_ee.hex_95.Thm_UpperTheory_V_Hi_Up_diag_of_cong
-- name    : UpperTheory.V.Hi.Up.diag_of_cong
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T14:16:10.889809+00:00
-- url     : https://prove2.me/theorems/ee95c67e-8c84-5a86-972e-c37732a476d8
-- title:
--   Up: diag of cong
-- statement:
--   The Up construction uses the diag of cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/UpOperatorEigenvalues/DiagOfCong.lean#L71-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/UpOperatorEigenvalues/DiagOfCong.lean#L71-L98

import Definitions.hex_4f.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_IsTheta
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_73.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_UpOperatorEigenvalues_DiagOfCong
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Polynomial ValuativeRel IsLocalRing GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.UnitaryBC UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.CaseU
open UpperTheory.V.W (Plc Lp HidaSetting Vl Resid LamObj UniversalOrdinaryDeterminantRing Pair)
open UpperTheory.V.HV (Coef)
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option synthInstance.maxHeartbeats 200000
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.Up

theorem UpperTheory.V.Hi.Up.diag_of_cong {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] {n N : ℕ} (hN : ‖(N : Qbar l)‖ = 1)
    (t : Fin n → Γ →* (Qbar l)ˣ) (ht : ∀ i g, t i g ^ N = 1) (ρ : Γ →* GL (Fin n) (Qbar l))
    (hρ : ∀ g, (∀ i, t i g = 1) → ρ g = 1)
    (h : ∀ g k, ‖(ρ g : Matrix (Fin n) (Fin n) (Qbar l)).charpoly.coeff k - (∏ i, (X - C (t i g : Qbar l))).coeff k‖ < 1) :
    ∃ P : GL (Fin n) (Qbar l), ∀ g, ((P * ρ g * P⁻¹ : GL (Fin n) (Qbar l)) : Matrix (Fin n) (Fin n) (Qbar l)) =
      Matrix.diagonal fun i => (t i g : Qbar l) := by sorry
