-- Prove2me | Theorems.hex_de.hex_af.Thm_LateralTheory_E_TruncationKernel_fgtInj
-- name    : LateralTheory.E.TruncationKernel.fgtInj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T15:54:55.371465+00:00
-- url     : https://prove2.me/theorems/deaf88e5-9e5b-5069-9990-9aa314075cba
-- title:
--   Truncation Kernel: fgt Inj
-- statement:
--   The Truncation Kernel construction uses the fgt Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncKerPf.lean#L84-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncKerPf.lean#L84-L84

import Definitions.hex_c2.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_KerLocPf
import Definitions.hex_85.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostCut
import Definitions.hex_7d.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_TruncKerPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescLocPf LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.TruncationKernel

theorem LateralTheory.E.TruncationKernel.fgtInj : FgtInj := by sorry
