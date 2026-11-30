-- Prove2me | Theorems.hex_fb.hex_a4.Thm_GroundTheory_Global_tendstoUniformlyOn_tsum_adelicFourier_inv_smul_algebraMap
-- name    : GroundTheory.Global.tendstoUniformlyOn_tsum_adelicFourier_inv_smul_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:17:11.667715+00:00
-- url     : https://prove2.me/theorems/fba45f4e-5740-5cde-8723-9a2d4830fdc1
-- title:
--   Global: tendsto Uniformly On tsum adelic Fourier inv smul algebra Map
-- statement:
--   The Global construction uses the tendsto Uniformly On tsum adelic Fourier inv smul algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoissonUniform.lean#L211-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoissonUniform.lean#L211-L217

import Mathlib
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.tendstoUniformlyOn_tsum_adelicFourier_inv_smul_algebraMap {F : 𝔸[K] → ℂ}
    (hF : F ∈ schwartzBruhat K) {C : Set (IdeleGroup K)} (hC : IsCompact C) :
    TendstoUniformlyOn (fun (s : Finset K) (a : IdeleGroup K) ↦
        ∑ ξ ∈ s, adelicFourier K F (a⁻¹ • algebraMap K 𝔸[K] ξ))
      (fun a ↦ ∑' ξ : K, adelicFourier K F (a⁻¹ • algebraMap K 𝔸[K] ξ)) atTop C := by sorry
