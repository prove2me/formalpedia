-- Prove2me | Theorems.hex_f9.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSecGlue_aeval_eq_ratioPt_acb484353b48
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSecGlue_aeval_eq_ratioPt_acb484353b48
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:32:13.43992+00:00
-- url     : https://prove2.me/theorems/f987fa26-6274-5e9f-b80c-deb1f266d581
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sec Glue aeval eq ratio Pt acb484353b48: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sec Glue
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sec Glue aeval eq ratio Pt acb484353b48 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sec Glue aeval eq ratio Pt acb484353b48 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowOfMemCellSec.lean#L25-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowOfMemCellSec.lean#L25-L44

import Mathlib
import Definitions.hex_34.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideTer
import Definitions.hex_2c.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowOfMemCellSec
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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomog)
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver chartRingOver cellMon)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowSecGlue
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSecGlue_aeval_eq_ratioPt_acb484353b48 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    {F : MRingOver S ι} {d : K → ℕ} (hF : IsMultiHomog F d) :
    aeval y F = aeval (ratioPt y c) F * ∏ k, y ⟨k, c k⟩ ^ d k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«RowSecGlue».«aeval_eq_ratioPt» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSecGlue_aeval_eq_ratioPt_acb484353b48
