-- Prove2me | Theorems.hex_f2.hex_54.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_full_omB
-- name    : PositivityTheory.ThKG.LocalRamifiedLeviRestriction.full_omB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:45:59.871781+00:00
-- url     : https://prove2.me/theorems/f254c8fd-3c11-5ad8-ade8-0ca9c5124065
-- title:
--   Local Ramified Levi Restriction: full om B
-- statement:
--   The Local Ramified Levi Restriction construction uses the full om B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/LocalMultiplicityOneIrreducibleGL.lean#L171-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/LocalMultiplicityOneIrreducibleGL.lean#L171-L182

import Definitions.hex_87.hex_77.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_KilEmpty
import Definitions.hex_5d.hex_63.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_LocalMultiplicityOneIrreducibleGL
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open GlobalTheory.WeilM Filter Topology ValuativeRel Matrix PositivityTheory.KCo GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [T2Space k]
  {n d d₁ : ℕ} (e : Fin d₁ ⊕ Bool ≃ Fin d) {W : Type} [AddCommGroup W] [Module ℂ W]
variable {e} {ν : kˣ →* ℂˣ} {L : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] W}

theorem PositivityTheory.ThKG.LocalRamifiedLeviRestriction.full_omB {m : ℕ} {ψ : Matrix (Fin n) (Fin m) k → ℂ} (h : Full ψ) (g : GL (Fin n) k) (g' : GL (Fin m) k) :
    Full fun Z : Matrix (Fin n) (Fin m) k => ψ (g.val * Z * g'.val) := by sorry
