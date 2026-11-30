-- Prove2me | Theorems.hex_e2.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_row_zero_b3f3c3cd0466
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_row_zero_b3f3c3cd0466
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:34:05.704946+00:00
-- url     : https://prove2.me/theorems/e2312cc4-95b6-4dcf-9161-cbd0cae631c5
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Double Cech row zero b3f3c3cd0466: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Double Cech row zero b3
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Double Cech row zero b3f3c3cd0466 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Double Cech row zero b3f3c3cd0466 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/UpdateEraseSubset.lean#L316-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/UpdateEraseSubset.lean#L316-L334

import Mathlib
import Definitions.hex_ae.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreMore
import Definitions.hex_fd.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KerAltSucc
import Definitions.hex_db.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisFurther
import Definitions.hex_5f.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDSq
import Definitions.hex_03.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_UpdateEraseSubset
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
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
  {Ω : Type} [Field Ω] [Algebra F Ω] {N : ℕ} {x : Fin (N + 1) → Ω} {y : (Σ k, ι k) → Ω}
  {M : Kleiman.Chart x → (∀ k, Finset (ι k)) → Submodule F Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_row_zero_b3f3c3cd0466 (hMI : ∀ J (I I' : ∀ k, Finset (ι k)), (∀ k, I k ⊆ I' k) → CellMeets y I' → M J I ≤ M J I')
    (hM : ∀ J I, ¬ CellMeets y I → M J I = ⊥)
    (T : Kleiman.SubSystem F x Ω) (hrow : ∀ J, CellAugExact F y (M J) ((T.sub J).restrictScalars F)) (p : ℕ) :
    LinearMap.ker (DoubleCech.hD y M hMI 0 p) = LinearMap.range (DoubleCech.aug y T M hrow p) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«DoubleCech».«row_zero» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_row_zero_b3f3c3cd0466
