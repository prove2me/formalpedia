-- Prove2me | Theorems.hex_fd.hex_48.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSecGlue_exists_mul_eq_pow_dade1c8145fd
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSecGlue_exists_mul_eq_pow_dade1c8145fd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:34:11.784063+00:00
-- url     : https://prove2.me/theorems/fd48dd5f-0de2-420b-b29d-8e6f5971771a
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sec Glue exists mul eq pow dade1c8145fd: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sec Glue
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sec Glue exists mul eq pow dade1c8145fd construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sec Glue exists mul eq pow dade1c8145fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowOfMemCellSec.lean#L50-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowOfMemCellSec.lean#L50-L76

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
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSecGlue_exists_mul_eq_pow_dade1c8145fd (y : (Σ k, ι k) → Ω) (k₀ : K) {N : ℕ} (e : ι k₀ ≃ Fin (N + 1))
    (J : Finset (Fin (N + 1))) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {t : MRingOver S ι}
    (ht : t ∈ cellMon S (baseCell k₀ e J fun k => {c k})) :
    ∃ (n : ℕ) (w : Ω), w ∈ chartRingOver S y c ∧
      w * aeval (ratioPt y c) t = (∏ j ∈ J, ratioPt y c ⟨k₀, e.symm j⟩) ^ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«RowSecGlue».«exists_mul_eq_pow» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSecGlue_exists_mul_eq_pow_dade1c8145fd
