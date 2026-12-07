-- Prove2me | Theorems.hex_f3.hex_ca.Thm_GlobalTheory_FinPl_Model_integrand_dual
-- name    : GlobalTheory.FinPl.Model.integrand_dual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:11:22.914+00:00
-- url     : https://prove2.me/theorems/f3ca0b84-646a-5bbd-a8e6-7175cec2700b
-- title:
--   Model: integrand dual
-- statement:
--   The Model construction uses the integrand dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/SingleMemIdAt.lean#L194-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/SingleMemIdAt.lean#L194-L207

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_35.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsInertPlOfInertOff
import Definitions.hex_1b.hex_38.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SingleMemIdAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Model
open GlobalTheory.AdelicU GlobalTheory.AdelicU.Supp
variable {D : D7}
attribute [local instance] GlobalTheory.FinPl.Model.relAt
attribute [local instance] GlobalTheory.FinPl.Model.locAt

theorem GlobalTheory.FinPl.Model.integrand_dual {V V₀ W : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ) (ψ : AddChar (AF D.host.F) ℂ) (f : WO V W → ℂ)
    (x a a' : Mx D W.rank ρ) (w₀ : WO V₀ W) :
    heisO ψ V W (d.extY W a') (heisO ψ V W (d.extX W x) (heisO ψ V W (d.ext0 W w₀) (heisO ψ V W (d.extY W a) f))) 0 =
      ψ (symplOH V W (d.extX W x) (d.extY W a) + symplOH V W (d.extX W x) (d.extY W a)) *
        heisO ψ V W (d.extY W (a' + a)) (heisO ψ V W (d.extX W x) (heisO ψ V W (d.ext0 W w₀) f)) 0 := by sorry
