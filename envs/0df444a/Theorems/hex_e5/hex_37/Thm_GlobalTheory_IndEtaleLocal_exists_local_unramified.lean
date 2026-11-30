-- Prove2me | Theorems.hex_e5.hex_37.Thm_GlobalTheory_IndEtaleLocal_exists_local_unramified
-- name    : GlobalTheory.IndEtaleLocal.exists_local_unramified
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:22:52.196993+00:00
-- url     : https://prove2.me/theorems/e537f8b6-ae24-47ea-8496-63f37d52e3a1
-- title:
--   Ind Etale Local: exists local unramified
-- statement:
--   The Ind Etale Local construction uses the exists local unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FlatMapMaximalIdealIsSeparable.lean#L60-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FlatMapMaximalIdealIsSeparable.lean#L60-L72

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_ac.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalUnramifiedOfIsIndEtale
import Definitions.hex_13.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FlatMapMaximalIdealIsSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits IsLocalRing
open GlobalTheory GlobalTheory.IndEtaleLocal

theorem GlobalTheory.IndEtaleLocal.exists_local_unramified {A S : Type} [CommRing A] [IsLocalRing A] [CommRing S]
    [IsLocalRing S] [Algebra A S] [IsLocalHom (algebraMap A S)]
    (h : GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (algebraMap A S)) (s : S) :
    ∃ (L : Type) (_ : CommRing L) (_ : IsLocalRing L) (_ : Algebra A L)
      (_ : IsLocalHom (algebraMap A L)) (_ : Algebra.FormallyUnramified A L)
      (_ : Algebra.EssFiniteType A L) (φ : L →ₐ[A] S) (_ : IsLocalHom φ) (x : L), φ x = s := by sorry
