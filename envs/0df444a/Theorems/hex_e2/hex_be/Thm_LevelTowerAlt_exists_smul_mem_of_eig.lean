-- Prove2me | Theorems.hex_e2.hex_be.Thm_LevelTowerAlt_exists_smul_mem_of_eig
-- name    : LevelTowerAlt.exists_smul_mem_of_eig
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:31:25.429146+00:00
-- url     : https://prove2.me/theorems/e2bea1b1-a81d-5c55-909d-a7d3cf409ac5
-- title:
--   Level Tower Alt: exists smul mem of eig
-- statement:
--   The Level Tower Alt construction uses the exists smul mem of eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsSmulMemOfEig.lean#L105-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsSmulMemOfEig.lean#L105-L135

import Definitions.hex_2c.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AbelianPartHeightLinear
import Definitions.hex_fb.hex_80.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemOfEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights TensorProduct

theorem LevelTowerAlt.exists_smul_mem_of_eig {R M O ι : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] [CommRing O]
    (ρ : O →+* Module.End R M) (σ : ι → (O →+* R)) (s : ι) (N : Submodule R M) (hN : N ≤ eigSp ρ (σ s))
    (T : Finset ι) (hT : ∀ t ∈ T, σ t ≠ σ s) :
    ∀ y ∈ eigSp ρ (σ s), y ∈ N ⊔ ⨆ t ∈ T, eigSp ρ (σ t) → ∃ d : R, d ≠ 0 ∧ d • y ∈ N := by sorry
