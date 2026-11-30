-- Prove2me | Theorems.hex_f4.hex_2c.Thm_GlobalTheory_HondaFunEq_funEqType_of_unit
-- name    : GlobalTheory.HondaFunEq.funEqType_of_unit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:26:03.808799+00:00
-- url     : https://prove2.me/theorems/f42c21c0-cbfd-44c2-926e-f4b2063ec714
-- title:
--   Honda Fun Eq: fun Eq Type of unit
-- statement:
--   The Honda Fun Eq construction uses the fun Eq Type of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HondaFunctionalEquationOneTermType.lean#L114-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HondaFunctionalEquationOneTermType.lean#L114-L124

import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_2d.hex_e8.Def_Formalism_TorsionNormIteration_LubinTateExample
import Definitions.hex_66.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFunctionalEquationOneTermType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
noncomputable section
open GlobalTheory GlobalTheory.HondaFunEq
variable {K : Type} [NormedField K]

theorem GlobalTheory.HondaFunEq.funEqType_of_unit {p q : ℕ} (hq : q ≠ 0) {σ : K →+* K} {g : K⟦X⟧}
    (hg : Formalism.G.IsFunEqTypeMv (ι := Unit) p q hq σ (g : MvPowerSeries Unit K)) :
    Formalism.G.IsFunEqType p q σ g := by sorry
