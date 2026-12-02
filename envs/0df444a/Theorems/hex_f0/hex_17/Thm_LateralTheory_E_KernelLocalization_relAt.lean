-- Prove2me | Theorems.hex_f0.hex_17.Thm_LateralTheory_E_KernelLocalization_relAt
-- name    : LateralTheory.E.KernelLocalization.relAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:55:56.97387+00:00
-- url     : https://prove2.me/theorems/f0176388-3333-5da1-84bf-6497b3863c40
-- title:
--   Kernel Localization: rel At
-- statement:
--   The Kernel Localization construction uses the rel At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PushColim.lean#L74-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PushColim.lean#L74-L113

import Definitions.hex_51.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_KernelLocalization_RangeOfBd
import Definitions.hex_36.hex_bc.Def_Development_EtaleCohomology_EtaleSheaves_KillKerPf
import Definitions.hex_ce.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_PushColim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescLocPf
open LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.KernelLocalization

theorem LateralTheory.E.KernelLocalization.relAt (hB1 : B1) (q : ℕ) (i n : ℤ) {D Y' O : CommRingCat.{0}} (φ' : D ⟶ Y') (hq : IsUnit (q : D)) (o : D ⟶ O)
    (hIE : IE o) (hBC : BC q i φ' o) (z : HR q i n φ') (hz : PP q i n φ' (fgt _ _ _ n z) = 0) :
    ∃ (E : CommRingCat.{0}) (e : D ⟶ E) (s : E ⟶ O) (Z : CommRingCat.{0}) (u : Y' ⟶ Z) (ψ : E ⟶ Z)
      (h : IsPushout φ' e u ψ), Et e ∧ e ≫ s = o ∧ RP q i n φ' e u ψ h.w z = 0 := by sorry
