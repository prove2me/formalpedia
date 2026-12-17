-- Prove2me | Theorems.hex_f2.hex_ca.Thm_GlobalTheory_Mum_PowLim_c_smul
-- name    : GlobalTheory.Mum.PowLim.c_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:17:05.07927+00:00
-- url     : https://prove2.me/theorems/f2ca1fc2-7366-51a8-93a9-39836dc38771
-- title:
--   Pow Lim: c smul
-- statement:
--   The Pow Lim construction uses the c smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgIdemBinv.lean#L249-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgIdemBinv.lean#L249-L262

import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_43.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_W8AddTransposeEqE8
import Definitions.hex_d7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvTranspose
import Definitions.hex_21.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordTensorDataMatrixActionRingHomProperties
import Definitions.hex_12.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionCompatibleWithDegeneration
import Definitions.hex_4c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordTensorDataLatticeFactorProps
import Definitions.hex_82.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgIdemBinv
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_e6.hex_60.Thm_GlobalTheory_Mum_Tens_c_smul
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.PowLim
variable {R : Type} [CommRing R] [IsDomain R]
variable (Q : GlobalTheory.PolDeg.Data R) (D' : DegPre R) {r : ℕ} (pr : Fin r → (D'.P.A ⟶ Q.B))
  (hl : IsLimit (Fan.mk D'.P.A pr)) (xe : D'.X ≃+ (Fin r → Q.X))

theorem GlobalTheory.Mum.PowLim.c_smul (hc : ∀ z i, D'.c z ≫ pr i = Q.c (xe z i)) (s : SymUnit r) :
    letI := mod xe s
    ∀ (a : TensO s) (y : D'.X), D'.c (a • y) = D'.c y ≫ act pr hl (TensO.mat s a) := by sorry
