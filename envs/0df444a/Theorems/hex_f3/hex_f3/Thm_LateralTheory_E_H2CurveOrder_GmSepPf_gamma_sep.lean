-- Prove2me | Theorems.hex_f3.hex_f3.Thm_LateralTheory_E_H2CurveOrder_GmSepPf_gamma_sep
-- name    : LateralTheory.E.H2CurveOrder.GmSepPf.gamma_sep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:56:07.242281+00:00
-- url     : https://prove2.me/theorems/f3f3b7d2-e4b3-4927-941b-002ac08789be
-- title:
--   Gm Sep Pf: gamma sep
-- statement:
--   The Gm Sep Pf construction uses the gamma sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/GmSepPf.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/GmSepPf.lean#L33-L42

import Definitions.hex_5d.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPf
import Definitions.hex_66.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_GmSepPf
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
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.GmSepPf

theorem LateralTheory.E.H2CurveOrder.GmSepPf.gamma_sep (V : Scheme.{0}) (S : Sieve V) (hS : S ∈ Scheme.etaleTopology V) (a b : Γ(V, ⊤))
    (h : ∀ (W : Scheme.{0}) (g : W ⟶ V), S.arrows g → g.appTop a = g.appTop b) : a = b := by sorry
