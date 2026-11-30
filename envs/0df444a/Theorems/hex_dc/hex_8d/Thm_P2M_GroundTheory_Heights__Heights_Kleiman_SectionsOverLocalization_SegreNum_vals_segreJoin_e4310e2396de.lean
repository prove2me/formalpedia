-- Prove2me | Theorems.hex_dc.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_vals_segreJoin_e4310e2396de
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_vals_segreJoin_e4310e2396de
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:32:47.426342+00:00
-- url     : https://prove2.me/theorems/dc8d9d9a-4d7b-5fa8-8655-d433d33f0d1b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num vals segre Join e4310e2396de: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num vals seg
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num vals segre Join e4310e2396de construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num vals segre Join e4310e2396de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L324-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L324-L338

import Mathlib
import Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial Filter
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
variable {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra F Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_vals_segreJoin_e4310e2396de (y : (Σ k, ι k) → Ω) (m₀ : ℕ) (m : K → ℕ) :
    vals F (segreJoin y) (Sum.elim (fun _ => m₀) m) = vals F y (fun k => m k + m₀) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SegreNum».«vals_segreJoin» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_vals_segreJoin_e4310e2396de
