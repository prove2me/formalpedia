-- Prove2me | Theorems.hex_fd.hex_a5.Thm_GlobalTheory_PDivGroup_SemiHom_range_rigOfOmega_eq_span
-- name    : GlobalTheory.PDivGroup.SemiHom.range_rigOfOmega_eq_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T09:09:56.301137+00:00
-- url     : https://prove2.me/theorems/fda58dc6-d52c-5d46-bc23-c241495c3be6
-- title:
--   Semi Hom: range rig Of Omega eq span
-- statement:
--   The Semi Hom construction uses the range rig Of Omega eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPullbackBasis.lean#L55-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPullbackBasis.lean#L55-L67

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_08.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPullbackBasis
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory
open GlobalTheory.PDivGroup

theorem GlobalTheory.PDivGroup.SemiHom.range_rigOfOmega_eq_span {p : ℕ} {R R' : Type} [CommRing R] [CommRing R']
    {σ : R →+* R'} {G : PDivGroup p R} {G' : PDivGroup p R'} (s : SemiHom σ G' G)
    (hs : Submodule.span R' (Set.range s.omega) = ⊤) :
    LinearMap.range G'.rigOfOmega =
      Submodule.span R' (s.rig '' (LinearMap.range G.rigOfOmega : Set G.RigExt)) := by sorry
