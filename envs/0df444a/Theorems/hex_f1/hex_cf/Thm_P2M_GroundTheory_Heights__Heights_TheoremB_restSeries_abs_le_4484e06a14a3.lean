-- Prove2me | Theorems.hex_f1.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_restSeries_abs_le_4484e06a14a3
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_restSeries_abs_le_4484e06a14a3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:54:16.131216+00:00
-- url     : https://prove2.me/theorems/f1cfe65b-d521-5241-a1ab-81d776d62df3
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B rest Series abs le 4484e06a14a3: P2 M Ground Theory Heights  Heights Theorem B rest Series abs le 4484e06a14a3
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B rest Series abs le 4484e06a14a3 construction uses the P2 M Ground Theory Heights  Heights Theorem B rest Series abs le 4484e06a14a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PRestPBound.lean#L18-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PRestPBound.lean#L18-L40

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_e7.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PRestPBound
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology

theorem P2M_GroundTheory_Heights__Heights_TheoremB_restSeries_abs_le_4484e06a14a3 (d : IndexData) (p : ℕ) (hp : 1 ≤ p) (φ : Equiv.Perm (Emb d))
    (Q : ℕ → Fin d.f → XPoly d) (τ : Fin d.f) (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    |restSeries d p φ Q τ k n| ≤ restCoeffBound d Q τ k * ((p : ℝ) ^ 2)⁻¹ ^ (n + 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«restSeries_abs_le» := P2M_GroundTheory_Heights__Heights_TheoremB_restSeries_abs_le_4484e06a14a3
