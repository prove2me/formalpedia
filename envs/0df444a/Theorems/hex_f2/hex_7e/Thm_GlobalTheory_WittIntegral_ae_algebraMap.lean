-- Prove2me | Theorems.hex_f2.hex_7e.Thm_GlobalTheory_WittIntegral_ae_algebraMap
-- name    : GlobalTheory.WittIntegral.ae_algebraMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:26:42.940554+00:00
-- url     : https://prove2.me/theorems/f27ecb43-39f0-517d-aa14-260ca68ab648
-- title:
--   Witt Integral: ae algebra Map
-- statement:
--   The Witt Integral construction uses the ae algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralWittTheoremAlmostAllPlaces.lean#L219-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralWittTheoremAlmostAllPlaces.lean#L219-L232

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ca.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorProperties
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_89.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralWittTheoremAlmostAllPlaces
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.WittIntegral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {d : ℕ} (b : Module.Basis (Fin d) F E)

theorem GlobalTheory.WittIntegral.ae_algebraMap : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, ∀ a : Fv F v,
    algebraMap (Fv F v) (Fv F v ⊗[F] E) a ∈ intV b v ↔ a ∈ v.adicCompletionIntegers F := by sorry
