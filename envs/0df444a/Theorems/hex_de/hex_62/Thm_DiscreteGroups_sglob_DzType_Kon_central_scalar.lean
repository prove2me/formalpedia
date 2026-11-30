-- Prove2me | Theorems.hex_de.hex_62.Thm_DiscreteGroups_sglob_DzType_Kon_central_scalar
-- name    : DiscreteGroups.sglob.DzType.Kon.central_scalar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:34:28.354129+00:00
-- url     : https://prove2.me/theorems/de626a08-b232-559c-944d-6eb32aad873d
-- title:
--   Kon: central scalar
-- statement:
--   The Kon construction uses the central scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzKSchur.lean#L17-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzKSchur.lean#L17-L51

import Mathlib
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_46.hex_ed.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
variable {G : Type} [Group G] [Fintype G]

theorem DiscreteGroups.sglob.DzType.Kon.central_scalar (τ : FDRep ℂ G) [Simple τ] (f : G → ℂ) (hf : ∀ x y : G, f (y * x * y⁻¹) = f x) :
    ∃ c : ℂ, (∀ v : τ, ∑ y, f y • τ.ρ y⁻¹ v = c • v) ∧
      c * (Module.finrank ℂ τ : ℂ) = ∑ y, f y * τ.character y⁻¹ := by sorry
