-- Prove2me | Theorems.hex_fa.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_germ_closedPoint_eq_appLE
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.germ_closedPoint_eq_appLE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:42:04.310039+00:00
-- url     : https://prove2.me/theorems/facfa034-f883-4437-beed-88a6e07124da
-- title:
--   Flag Bun: germ closed Point eq app LE
-- statement:
--   The Flag Bun construction uses the germ closed Point eq app LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperDominatingSurjective.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperDominatingSurjective.lean#L14-L20

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_56.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperDominatingSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.germ_closedPoint_eq_appLE {R : CommRingCat.{0}} [IsLocalRing R] (f : Spec R ⟶ X) (U : X.Opens)
    (hU : f (IsLocalRing.closedPoint R) ∈ U) :
    X.presheaf.germ U _ hU ≫ Scheme.stalkClosedPointTo f =
      f.appLE U ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem f hU).ge ≫ (Scheme.ΓSpecIso R).hom := by sorry
