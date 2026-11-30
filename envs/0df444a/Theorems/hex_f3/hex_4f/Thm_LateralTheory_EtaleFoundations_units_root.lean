-- Prove2me | Theorems.hex_f3.hex_4f.Thm_LateralTheory_EtaleFoundations_units_root
-- name    : LateralTheory.EtaleFoundations.units_root
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:53:10.523552+00:00
-- url     : https://prove2.me/theorems/f34f68a3-527d-53ba-8a4d-d1de19aa2e63
-- title:
--   Etale Foundations: units root
-- statement:
--   The Etale Foundations construction uses the units root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/KumExistsPf.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/KumExistsPf.lean#L52-L58

import Definitions.hex_ca.hex_db.Def_Development_EtaleCohomology_TateTwists_EtaleKummerClassSpecificationOfExistenceNaturali
import Definitions.hex_e6.hex_f4.Def_Development_EtaleCohomology_TateTwists_KumExistsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.units_root {q : ℕ} {X U V : Scheme.{0}} (u : (Γ(X, ⊤))ˣ) (x : U ⟶ X) (g : V ⟶ U) (w : (Γ(U, ⊤))ˣ)
    (h : w ^ q = Units.map x.appTop.hom.toMonoidHom u) :
    (Units.map g.appTop.hom.toMonoidHom w) ^ q = Units.map (g ≫ x).appTop.hom.toMonoidHom u := by sorry
