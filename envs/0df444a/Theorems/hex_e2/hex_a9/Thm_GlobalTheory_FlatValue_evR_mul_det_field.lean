-- Prove2me | Theorems.hex_e2.hex_a9.Thm_GlobalTheory_FlatValue_evR_mul_det_field
-- name    : GlobalTheory.FlatValue.evR_mul_det_field
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T14:25:55.166478+00:00
-- url     : https://prove2.me/theorems/e2a906f9-4636-58fe-a2d3-c1a61375f445
-- title:
--   Flat Value: ev R mul det field
-- statement:
--   The Flat Value construction uses the ev R mul det field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatSectionValueEqMulDetInv.lean#L38-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatSectionValueEqMulDetInv.lean#L38-L53

import Mathlib
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_3a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedSectionExponentShift
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_1b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFrameRingOverTestRingStatement
import Definitions.hex_85.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatSectionValueEqMulDetInv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.Frames NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.DefPt ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix Classical
open GlobalTheory GlobalTheory.FlatValue
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.FlatValue.evR_mul_det_field (hq : Dw.q = 0) (τ : Psi H) {f : Rul Xo c} (hf : f ∈ secZ Xo c (exOf Dw (flatWt Dw τ) 0))
    (K : Type) [Field K] [Algebra c.F K] (z y : FrPt Xo c K) (Y : Mats Dw K) (u : Kˣ) (hY : ∀ b, (Y b).det ≠ 0)
    (h : FrChg (fun b => (Y b)ᵀ) (u : K) z y) : evR Xo c f y * (Y τ.1).det = evR Xo c f z := by sorry
