-- Prove2me | Theorems.hex_f0.hex_98.Thm_GlobalTheory_SecLift_integral_four
-- name    : GlobalTheory.SecLift.integral_four
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:50:21.074483+00:00
-- url     : https://prove2.me/theorems/f098a234-6e4d-5e9d-adc4-378dd1510159
-- title:
--   Sec Lift: integral four
-- statement:
--   The Sec Lift construction uses the integral four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointIntertwines.lean#L66-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointIntertwines.lean#L66-L73

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_b2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointIntertwines
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SecLift
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S)

theorem GlobalTheory.SecLift.integral_four {X : Type} [MeasurableSpace X] {μ : Measure X} {f1 f2 f3 f4 : X → ℂ} (i1 : Integrable f1 μ)
    (i2 : Integrable f2 μ) (i3 : Integrable f3 μ) (i4 : Integrable f4 μ) (a : ℂ := Complex.I) :
    ∫ g, (f1 g - f2 g - a * f3 g + a * f4 g) ∂μ =
      ∫ g, f1 g ∂μ - ∫ g, f2 g ∂μ - a * ∫ g, f3 g ∂μ + a * ∫ g, f4 g ∂μ := by sorry
