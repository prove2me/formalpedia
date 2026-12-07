-- Prove2me | Theorems.hex_e4.hex_1d.Thm_P2M_GlobalTheory_CompanionTheory_LFUDom__0_integral_mul_62344f516c49
-- name    : P2M_GlobalTheory_CompanionTheory_LFUDom__0_integral_mul_62344f516c49
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:16.587827+00:00
-- url     : https://prove2.me/theorems/e41d95f4-9193-53ce-80c0-962c073f54b2
-- title:
--   P2 M Global Theory Companion Theory LFUDom  0 integral mul 62344f516c49: P2 M Global Theory Companion Theory LFUDom  0 integral mul 62344f516c49
-- statement:
--   The P2 M Global Theory Companion Theory LFUDom  0 integral mul 62344f516c49 construction uses the P2 M Global Theory Companion Theory LFUDom  0 integral mul 62344f516c49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalInnerProductLeftIntegral.lean#L22-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalInnerProductLeftIntegral.lean#L22-L39

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_73.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalInnerProductLeftIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.LFUDom
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom

theorem P2M_GlobalTheory_CompanionTheory_LFUDom__0_integral_mul_62344f516c49 {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (κ : GL (Fin 2) F) (hκ : κ ∈ integralGL F 2)
    (X : Matrix (Fin 2) (Fin 3) F) :
    Ad3.LFS.Φ0 F ((κ : Matrix (Fin 2) (Fin 2) F) * X) = Ad3.LFS.Φ0 F X := by sorry

alias «GlobalTheory».«CompanionTheory».«LFUDom».«Φ0_integral_mul» := P2M_GlobalTheory_CompanionTheory_LFUDom__0_integral_mul_62344f516c49
