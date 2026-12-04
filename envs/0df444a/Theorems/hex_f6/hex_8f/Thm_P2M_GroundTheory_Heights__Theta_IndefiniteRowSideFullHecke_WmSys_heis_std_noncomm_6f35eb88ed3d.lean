-- Prove2me | Theorems.hex_f6.hex_8f.Thm_P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_heis_std_noncomm_6f35eb88ed3d
-- name    : P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_heis_std_noncomm_6f35eb88ed3d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:36.257788+00:00
-- url     : https://prove2.me/theorems/f68f32cf-8482-5cac-8c99-2f8773bbea04
-- title:
--   P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys heis std noncomm 6f35eb88ed3d: P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys heis std noncomm 6f35eb88
-- statement:
--   The P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys heis std noncomm 6f35eb88ed3d construction uses the P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys heis std noncomm 6f35eb88ed3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/ExistsInverseFontaineElementMemFilNegOne.lean#L602-L607
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/ExistsInverseFontaineElementMemFilNegOne.lean#L602-L607

import Mathlib
import Definitions.hex_0d.hex_1f.Def_GroundTheory_AutomorphicForms_HermitianSpaces
import Definitions.hex_f0.hex_40.Def_GroundTheory_HeightsAndTheta_Theta_GaussianExample
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_99.hex_fa.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_ExistsInverseFontaineElementMemFilNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta GroundTheory.Heights₂.Theta.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Theta.IndefiniteRowSideFullHecke.WmSys
open GroundTheory.Automorphic GroundTheory.Heights₂.Theta MeasureTheory TensorProduct NumberField
open scoped NNReal ENNReal SchwartzMap NumberField.AdeleRing
noncomputable section

theorem P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_heis_std_noncomm_6f35eb88ed3d :
    (⟨(1, 0), 0⟩ * ⟨(0, 1), 0⟩ : Heis (stdSymp ℝ)) ≠ ⟨(0, 1), 0⟩ * ⟨(1, 0), 0⟩ := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IndefiniteRowSideFullHecke».«WmSys».«heis_std_noncomm» := P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_heis_std_noncomm_6f35eb88ed3d
