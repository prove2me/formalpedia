-- Prove2me | Theorems.hex_f4.hex_7f.Thm_GlobalTheory_TopLaw_phiT_act
-- name    : GlobalTheory.TopLaw.phiT_act
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:21:27.72297+00:00
-- url     : https://prove2.me/theorems/f47f24e8-3ee4-5ecd-984b-500f760ef500
-- title:
--   Top Law: phi T act
-- statement:
--   The Top Law construction uses the phi T act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmulCompSmul.lean#L56-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmulCompSmul.lean#L56-L69

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistedStartColumnReading
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_b8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelGroupNeTopNeBot
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_6e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HomConjEquivMemHomAt
import Definitions.hex_b3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopInvariant
import Definitions.hex_a0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtFormOfMemStdAt
import Definitions.hex_ab.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopSource
import Definitions.hex_62.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetGen
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetSym
import Definitions.hex_b9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetTwist
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TopStep
noncomputable section
open GlobalTheory GlobalTheory.TopLaw
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.TopLaw.phiT_act {a b : ℕ} {ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))} (d : Deco E a ST SG) (d' : Deco E b ST SG')
    (γ : Sp E a ≃ₗ[E] Sp E a) (γ' : Sp E b ≃ₗ[E] Sp E b) (h : GLG E a SG) (h' : GLG E b SG') (x : HomE E a b) :
    phiT K (d.act γ h) (d'.act γ' h') (γ'.toLinearMap ∘ₗ x ∘ₗ γ.symm.toLinearMap) = phiT K d d' x := by sorry
