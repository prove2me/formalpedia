-- Prove2me | Theorems.hex_e6.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleLineBaseProof_intNum_eq_intNumL_ebd0cfe9dad9
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleLineBaseProof_intNum_eq_intNumL_ebd0cfe9dad9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:18:41.660048+00:00
-- url     : https://prove2.me/theorems/e6e9d726-b71b-5ad7-b17b-15e57a196e07
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Flag Bundle Line Base Proof int Num eq int Num L ebd0cfe9dad9: P2 M Ground Theory Heights  Heights Numbers DVR Flag Bundle Line Base Proof int Num eq in
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Flag Bundle Line Base Proof int Num eq int Num L ebd0cfe9dad9 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Flag Bundle Line Base Proof int Num eq int Num L ebd0cfe9dad9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PFlagBundleLineBase.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PFlagBundleLineBase.lean#L17-L21

import Mathlib
import Definitions.hex_e4.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagBundle
import Definitions.hex_d8.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagLineSection
import Definitions.hex_dc.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagLineDegree
import Definitions.hex_82.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PNumericalSegre
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_fe.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagBundleLineBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.NumbersDVR.FlagBundleLineBaseProof

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleLineBaseProof_intNum_eq_intNumL_ebd0cfe9dad9 {K : Type*} [DecidableEq K] {ι : K → Type*} (F : Type*) [Field F]
    (P : Ideal (MRing ι F)) {n : ℕ} (bs : Fin n → K → ℤ) :
    intNum F P bs = intNumL F P (List.ofFn bs) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«FlagBundleLineBaseProof».«intNum_eq_intNumL» := P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleLineBaseProof_intNum_eq_intNumL_ebd0cfe9dad9
