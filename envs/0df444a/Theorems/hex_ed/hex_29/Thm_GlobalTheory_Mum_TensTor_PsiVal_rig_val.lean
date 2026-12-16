-- Prove2me | Theorems.hex_ed.hex_29.Thm_GlobalTheory_Mum_TensTor_PsiVal_rig_val
-- name    : GlobalTheory.Mum.TensTor.PsiVal.rig_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:30:57.111472+00:00
-- url     : https://prove2.me/theorems/ed299b14-9170-550d-bcd2-074aedb663e0
-- title:
--   Psi Val: rig val
-- statement:
--   The Psi Val construction uses the rig val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDataPsiValuesThroughBundleIso.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDataPsiValuesThroughBundleIso.lean#L64-L67

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFacts
import Definitions.hex_7a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataPsiValuesThroughBundleIso
import Theorems.hex_23.hex_8a.Thm_GlobalTheory_ArcPull_rig_val
import Theorems.hex_c4.hex_75.Thm_GlobalTheory_ArcTransport_rig_val
import Theorems.hex_c1.hex_ad.Thm_GlobalTheory_BoxFamily_rig_val
import Theorems.hex_25.hex_cd.Thm_GlobalTheory_PullInt_rig_val
import Theorems.hex_8d.hex_3e.Thm_GlobalTheory_RigCmpPf_rig_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory.Ex GlobalTheory.Mum.TensTor
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.TensTor GlobalTheory.Mum.TensTor.PsiVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {r : ℕ} {W : Matrix (Fin r) (Fin r) ℤ}
  {F : Type} [Field F] [Algebra (FractionRing R) F] {N N' : NumD F}

theorem GlobalTheory.Mum.TensTor.PsiVal.rig_val (ν : NumOf D F N) (z : Sp F) :
    val (LB.pullGen D.P.L _ _ D.rig (toUnit (TK R)).left) (jFK (R := R) F) z ν.J = val D.rig (jFK (R := R) F ≫ jK R) z ν.J := by sorry
