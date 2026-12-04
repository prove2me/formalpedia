-- Prove2me | Theorems.hex_f0.hex_90.Thm_GlobalTheory_CompanionTheory_SatakeTyping_esymm_eq_evalAt
-- name    : GlobalTheory.CompanionTheory.SatakeTyping.esymm_eq_evalAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:06:23.961605+00:00
-- url     : https://prove2.me/theorems/f090a7e5-3d49-54cb-b979-ce8101bd9b51
-- title:
--   Satake Typing: esymm eq eval At
-- statement:
--   The Satake Typing construction uses the esymm eq eval At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinusculeSetEqDoubleCoset.lean#L215-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinusculeSetEqDoubleCoset.lean#L215-L223

import Mathlib
import Definitions.hex_32.hex_4d.Def_P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
import Definitions.hex_5c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSatakeLeOfUnitarySphericalGL
import Definitions.hex_2c.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinusculeSetEqDoubleCoset
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.LFun GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
  GroundTheory.Automorphic.GLnLocal PositivityTheory.JacquetShalikaLocal Matrix
open ValuativeRel (valuation)
open scoped ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeTyping
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))

theorem GlobalTheory.CompanionTheory.SatakeTyping.esymm_eq_evalAt {n : ℕ} (z : Fin n → ℂˣ) (r : ℕ) :
    ((Finset.univ.val.map z).map fun b : ℂˣ => (b : ℂ)).esymm r = evalAt z (esymmL n r) := by sorry
