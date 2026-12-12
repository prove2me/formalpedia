-- Prove2me | Theorems.hex_f1.hex_b4.Thm_GlobalTheory_TwV_FnlAwayCpl_f_eq_on_at
-- name    : GlobalTheory.TwV.FnlAwayCpl.f_eq_on_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:40:51.103337+00:00
-- url     : https://prove2.me/theorems/f1b425ae-62dc-562c-90bf-87be9f07b9b7
-- title:
--   Fnl Away Cpl: f eq on at
-- statement:
--   The Fnl Away Cpl construction uses the f eq on at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartFunctionalEqOfAgreeBadPlacesAllSteps.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartFunctionalEqOfAgreeBadPlacesAllSteps.lean#L15-L31

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_12.hex_11.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompanionLatticeVectorLocalMemDualBaseCompletionStatement
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_e0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartFunctionalEqOfAgreeBadPlacesAllSteps
import Theorems.hex_fa.hex_14.Thm_Formalism_L2_Ker_IntOff_hat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV Formalism.UG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.FnlAwayCpl
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.TwV.FnlAwayCpl.f_eq_on_at {d d₁ : Deco E n ST SG} (hd : d.Ok) (hd₁ : d₁.Ok) (P : ST) (hat : d₁.at P.1 = d.at P.1)
    (h : ∀ w ∈ d.N, w ∈ d₁.N → d₁.f P w = d.f P w) : ∀ y ∈ d.at P.1, d₁.f P y = d.f P y := by sorry
