-- Prove2me | Theorems.hex_f0.hex_62.Thm_GlobalTheory_Hk3_MinuscTop_minorLe_diag
-- name    : GlobalTheory.Hk3.MinuscTop.minorLe_diag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:36:00.328895+00:00
-- url     : https://prove2.me/theorems/f062b542-6d19-5b57-9749-227ef6602e47
-- title:
--   Minusc Top: minor Le diag
-- statement:
--   The Minusc Top construction uses the minor Le diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ElementaryDivisorsMulMinusculeTopTerm.lean#L183-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ElementaryDivisorsMulMinusculeTopTerm.lean#L183-L218

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsMulMinusculeTopTerm
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.MinuscTop
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
local notation "Γ" => WithZero (Multiplicative ℤ)
variable {ϖ : L}

theorem GlobalTheory.Hk3.MinuscTop.minorLe_diag (q : Γ) (hq : q < 1) (hϖ : Valued.v ϖ = q) {μ ω : Fin n → ℕ} (hμ : Antitone μ) (hω : Antitone ω)
    {h : Matrix (Fin n) (Fin n) L} (hh : ∀ i j, h i j ∈ Formalism.UG.intL L) (j : ℕ) :
    MinorLe (q ^ (∑ i ∈ Finset.univ.filter (fun i : Fin n => j ≤ (i : ℕ)), μ i +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => j ≤ (i : ℕ)), ω i))
      (Finset.univ.filter fun i : Fin n => j ≤ (i : ℕ)).card
      (Matrix.diagonal (fun i => ϖ ^ μ i) * h * Matrix.diagonal (fun i => ϖ ^ ω i)) := by sorry
