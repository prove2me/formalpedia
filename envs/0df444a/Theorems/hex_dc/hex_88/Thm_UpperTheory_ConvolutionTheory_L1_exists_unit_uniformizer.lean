-- Prove2me | Theorems.hex_dc.hex_88.Thm_UpperTheory_ConvolutionTheory_L1_exists_unit_uniformizer
-- name    : UpperTheory.ConvolutionTheory.L1.exists_unit_uniformizer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:26:25.20038+00:00
-- url     : https://prove2.me/theorems/dc880b63-b9ef-55a1-a2e9-2a7630e0a91e
-- title:
--   L1: exists unit uniformizer
-- statement:
--   The L1 construction uses the exists unit uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/SphIso.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/SphIso.lean#L26-L31

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_f4.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SphIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel
open GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.Spherical
open GroundTheory.Automorphic.HeckeAlgebra
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1
variable {F F' : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']

theorem UpperTheory.ConvolutionTheory.L1.exists_unit_uniformizer (c : F ≃+* F') (hv : ∀ x, c x ∈ 𝒪[F'] ↔ x ∈ 𝒪[F]) :
    ∃ u : (𝒪[F'])ˣ, c (uniformizer F : F) = (uniformizer F' : F') * ((u : 𝒪[F']) : F') := by sorry
