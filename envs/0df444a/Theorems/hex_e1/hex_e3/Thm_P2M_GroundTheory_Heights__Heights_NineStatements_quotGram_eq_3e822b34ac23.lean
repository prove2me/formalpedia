-- Prove2me | Theorems.hex_e1.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_quotGram_eq_3e822b34ac23
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_quotGram_eq_3e822b34ac23
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:45:07.195797+00:00
-- url     : https://prove2.me/theorems/e1e30d32-0a42-50d5-850f-b1fe194210b5
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements quot Gram eq 3e822b34ac23: P2 M Ground Theory Heights  Heights Nine Statements quot Gram eq 3e822b34ac23
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements quot Gram eq 3e822b34ac23 construction uses the P2 M Ground Theory Heights  Heights Nine Statements quot Gram eq 3e822b34ac23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PhiISemipositive.lean#L35-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PhiISemipositive.lean#L35-L51

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_8d.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightsNormal
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree Metric
open ReciprocityTheory.AnForm.A (IsPsh)
open scoped Matrix ComplexOrder
variable {k : ℕ}
variable {ρ m : Type} [Fintype ρ] [Fintype m]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_quotGram_eq_3e822b34ac23 [DecidableEq ρ] (v : ρ → Fin k → ℂ) (u : m → Fin k → ℂ) (hv : IsUnit (gramVec v).det) :
    quotGram v u =
      gramVec u - (colMat u)ᴴ * colMat v * (gramVec v)⁻¹ * ((colMat v)ᴴ * colMat u) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«quotGram_eq» := P2M_GroundTheory_Heights__Heights_NineStatements_quotGram_eq_3e822b34ac23
