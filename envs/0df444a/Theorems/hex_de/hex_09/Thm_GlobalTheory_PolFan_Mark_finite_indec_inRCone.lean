-- Prove2me | Theorems.hex_de.hex_09.Thm_GlobalTheory_PolFan_Mark_finite_indec_inRCone
-- name    : GlobalTheory.PolFan.Mark.finite_indec_inRCone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:31:05.736404+00:00
-- url     : https://prove2.me/theorems/de09f5f8-e1c0-52e3-bc88-1263f639530a
-- title:
--   Mark: finite indec in RCone
-- statement:
--   The Mark construction uses the finite indec in RCone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteBilinFormAbsLe.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteBilinFormAbsLe.lean#L52-L56

import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_bd.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteBilinFormAbsLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.Mark

theorem GlobalTheory.PolFan.Mark.finite_indec_inRCone (X : Type) [AddCommGroup X] [Module.Finite ℤ X] (m : ℕ)
    (τ : Fin m → LinearMap.BilinForm ℤ X) :
    {x : LinearMap.BilinForm ℤ X | InRCone τ x ∧ x ≠ 0 ∧
      ∀ y z, InRCone τ y → InRCone τ z → y ≠ 0 → z ≠ 0 → y + z ≠ x}.Finite := by sorry
