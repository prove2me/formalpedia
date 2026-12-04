-- Prove2me | Theorems.hex_ee.hex_06.Thm_GlobalTheory_HolDict_HolTo_smooth_of_holFn
-- name    : GlobalTheory.HolDict.HolTo.smooth_of_holFn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:30:29.124483+00:00
-- url     : https://prove2.me/theorems/ee06f692-1a4d-5b4c-b5af-39d530be8e50
-- title:
--   Hol To: smooth of hol Fn
-- statement:
--   The Hol To construction uses the smooth of hol Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmFnAndKilledFnOfHolFn.lean#L208-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmFnAndKilledFnOfHolFn.lean#L208-L240

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_ae.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmFnAndKilledFnOfHolFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.HolTo
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.HolDict.HolTo.smooth_of_holFn {Hm : ι → Mt n} {q : ι → ℕ} {x₀ : ι → Mt n} {w : ι → Fin n → ℤ}
    (h : ∀ τ, OrthFr (Hm τ) (q τ) (x₀ τ)) {f : (ι → Mt n) → ℂ} (hf : HolFn Hm q x₀ w f) : SmFn Hm f := by sorry
