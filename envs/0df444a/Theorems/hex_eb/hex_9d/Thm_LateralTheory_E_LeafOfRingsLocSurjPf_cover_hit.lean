-- Prove2me | Theorems.hex_eb.hex_9d.Thm_LateralTheory_E_LeafOfRingsLocSurjPf_cover_hit
-- name    : LateralTheory.E.LeafOfRingsLocSurjPf.cover_hit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:54:54.583755+00:00
-- url     : https://prove2.me/theorems/eb9d0f43-47aa-52e5-976d-4027a4a6841e
-- title:
--   Leaf Of Rings Loc Surj Pf: cover hit
-- statement:
--   The Leaf Of Rings Loc Surj Pf construction uses the cover hit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOfRingsLocSurjPf.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOfRingsLocSurjPf.lean#L8-L12

import Definitions.hex_5d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecKillCut
import Definitions.hex_3b.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_LeafOfRingsLocSurjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafOfRingsLocSurjPf

theorem LateralTheory.E.LeafOfRingsLocSurjPf.cover_hit {X : Scheme.{0}} (S : Sieve X) (hS : S ∈ Scheme.etaleTopology X) (x : X) :
    ∃ (U : Scheme.{0}) (w : U ⟶ X), Etale w ∧ x ∈ Set.range w ∧ S.arrows w := by sorry
