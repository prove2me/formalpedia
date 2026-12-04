-- Prove2me | Theorems.hex_eb.hex_1a.Thm_GroundTheory_Automorphic_MultiplicityOne_integrableOn_whittakerOne
-- name    : GroundTheory.Automorphic.MultiplicityOne.integrableOn_whittakerOne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:13.61556+00:00
-- url     : https://prove2.me/theorems/eb1a7e26-35b3-5085-b5c9-b9fded24118f
-- title:
--   Multiplicity One: integrable On whittaker One
-- statement:
--   The Multiplicity One construction uses the integrable On whittaker One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Functional.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Functional.lean#L43-L49

import Mathlib
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
import Definitions.hex_b4.hex_91.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Functional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n

theorem GroundTheory.Automorphic.MultiplicityOne.integrableOn_whittakerOne {ϕ : normOneGL K n → ℂ} (hc : Continuous ϕ) (x : normOneGL K n) :
    IntegrableOn (fun X => ϕ (uOne X * x) * (GroundTheory.Global.adelicChar K (-supSum 0 X) : ℂ))
      (vecDomain K (Pos n)) (vecMeasure K (Pos n)) := by sorry
