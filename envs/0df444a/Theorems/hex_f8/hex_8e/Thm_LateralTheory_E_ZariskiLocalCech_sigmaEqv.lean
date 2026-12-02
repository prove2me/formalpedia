-- Prove2me | Theorems.hex_f8.hex_8e.Thm_LateralTheory_E_ZariskiLocalCech_sigmaEqv
-- name    : LateralTheory.E.ZariskiLocalCech.sigmaEqv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:40:45.651216+00:00
-- url     : https://prove2.me/theorems/f88ef253-8ddf-5e7d-afc6-63dc378dec78
-- title:
--   Zariski Local Cech: sigma Eqv
-- statement:
--   The Zariski Local Cech construction uses the sigma Eqv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZariskiLocalCech.lean#L28-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZariskiLocalCech.lean#L28-L39

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_4b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_ZariskiLocalCech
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
open LateralTheory LateralTheory.E LateralTheory.E.ZariskiLocalCech
variable {R : Type} [CommRing R] {F : Shv R}

theorem LateralTheory.E.ZariskiLocalCech.sigmaEqv (hC : t_E3Cut.Coprod) {ι : Type} {Y X : ι → Scheme.{0}} (f : ∀ j, Y j ⟶ X j)
    (hf : ∀ j, Eqv R (sch.map (f j)) F) : Eqv R (sch.map (Limits.Sigma.map f)) F := by sorry
