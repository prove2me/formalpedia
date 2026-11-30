-- Prove2me | Theorems.hex_e7.hex_d9.Thm_LateralTheory_E_FMrangePfQc_finset_idem
-- name    : LateralTheory.E.FMrangePfQc.finset_idem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:30:01.39814+00:00
-- url     : https://prove2.me/theorems/e7d9e276-d943-524a-9559-e21ed927e022
-- title:
--   FMrange Pf Qc: finset idem
-- statement:
--   The FMrange Pf Qc construction uses the finset idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FMrangePfQc.lean#L8-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FMrangePfQc.lean#L8-L39

import Definitions.hex_d3.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_FMrangePf
import Definitions.hex_30.hex_2d.Def_Development_EtaleCohomology_EtaleSheaves_FMrangePfQc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.BuildCut LateralTheory.E.SysFMPf LateralTheory.E.FMrangePf
open LateralTheory LateralTheory.E LateralTheory.E.FMrangePfQc

theorem LateralTheory.E.FMrangePfQc.finset_idem {W : Type} [CommRing W] (hW : ProdACF W) (t : Finset W) :
    ∃ e : W, IsIdempotentElem e ∧ ∀ p : PrimeSpectrum W, p ∈ (PrimeSpectrum.zeroLocus (t : Set W))ᶜ ↔ e ∉ p.asIdeal := by sorry
