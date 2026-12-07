-- Prove2me | Theorems.hex_fc.hex_ae.Thm_GlobalTheory_CompanionTheory_CuspGAK_unip1
-- name    : GlobalTheory.CompanionTheory.CuspGAK.unip1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:37.679835+00:00
-- url     : https://prove2.me/theorems/fcae881c-50c4-55a3-b085-ca4abbb340b3
-- title:
--   Cusp GAK: unip1
-- statement:
--   The Cusp GAK construction uses the unip1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondPositionBijective.lean#L76-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondPositionBijective.lean#L76-L85

import Mathlib
import Definitions.hex_16.hex_37.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdFormOf
import Definitions.hex_26.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondPositionBijective
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure)
open scoped NumberField.AdeleRing
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspGAK
variable (K : Type) [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.CuspGAK.unip1 (y : Fin 2 → 𝔸[K]) :
    (unipGL (fun p => y ((Equiv.ofBijective pos1 first_position_bijective).symm p)) : AdelicGLn.AdelicGL K 3) =
      uni (y 0) (y 1) 0 := by sorry
