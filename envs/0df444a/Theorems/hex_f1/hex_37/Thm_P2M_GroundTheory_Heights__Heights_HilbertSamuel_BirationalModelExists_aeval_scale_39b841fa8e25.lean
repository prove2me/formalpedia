-- Prove2me | Theorems.hex_f1.hex_37.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_aeval_scale_39b841fa8e25
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_aeval_scale_39b841fa8e25
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:10:36.82911+00:00
-- url     : https://prove2.me/theorems/f1373eb0-fc96-5226-b769-d91f446aed3b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists aeval scale 39b841fa8e25: P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists aeval scale 39b841fa8e25
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists aeval scale 39b841fa8e25 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists aeval scale 39b841fa8e25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBirationalModelExists.lean#L34-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBirationalModelExists.lean#L34-L47

import Mathlib
import Definitions.hex_5d.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalModelExists
import Definitions.hex_10.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogX
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BirationalModelExists
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_aeval_scale_39b841fa8e25 {S : Type*} [CommRing S] [Algebra ℤ S] {g : MRing ι} {a : K → ℕ} (hg : IsMultiHomog g a)
    (z : (Σ k, ι k) → S) (u : K → S) :
    aeval (fun p => z p * u p.1) g = aeval z g * ∏ k, u k ^ a k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BirationalModelExists».«aeval_scale» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_aeval_scale_39b841fa8e25
