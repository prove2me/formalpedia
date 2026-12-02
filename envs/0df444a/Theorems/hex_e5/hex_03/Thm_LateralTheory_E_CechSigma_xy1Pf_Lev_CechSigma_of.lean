-- Prove2me | Theorems.hex_e5.hex_03.Thm_LateralTheory_E_CechSigma_xy1Pf_Lev_CechSigma_of
-- name    : LateralTheory.E.CechSigma_xy1Pf_Lev.CechSigma_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T16:02:37.234683+00:00
-- url     : https://prove2.me/theorems/e5037382-974b-5dbd-9987-7f258056f3c9
-- title:
--   Cech Sigma xy1 Pf Lev: Cech Sigma of
-- statement:
--   The Cech Sigma xy1 Pf Lev construction uses the Cech Sigma of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechSigmaOf.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechSigmaOf.lean#L32-L33

import Definitions.hex_7a.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_EqvOfCompRight
import Definitions.hex_5a.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_CechSigmaOf
import Theorems.hex_01.hex_0d.Thm_LateralTheory_E_CechSigmaProof_CechSigma_of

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
open LateralTheory LateralTheory.E LateralTheory.E.CechSigma_xy1Pf_Lev
open LateralTheory.E.CechSigmaProof

theorem LateralTheory.E.CechSigma_xy1Pf_Lev.CechSigma_of (hY : CechYoneda) (hS : SchemeLevel) : ZariskiLocalCech.CechSigma := by sorry
