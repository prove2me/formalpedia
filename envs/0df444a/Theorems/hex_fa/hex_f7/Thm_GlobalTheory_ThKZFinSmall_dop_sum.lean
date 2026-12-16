-- Prove2me | Theorems.hex_fa.hex_f7.Thm_GlobalTheory_ThKZFinSmall_dop_sum
-- name    : GlobalTheory.ThKZFinSmall.dop_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:18:44.943992+00:00
-- url     : https://prove2.me/theorems/faf77037-850c-5d31-bbe7-041d985b4ffe
-- title:
--   Th KZFin Small: dop sum
-- statement:
--   The Th KZFin Small construction uses the dop sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialThetaKernelCenterFinite.lean#L27-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialThetaKernelCenterFinite.lean#L27-L52

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_86.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordHolomorphicAndUniform
import Definitions.hex_52.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataThetaLinear
import Definitions.hex_5b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataTensorDecompositionStatement
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToGAdInfPointsStatement
import Definitions.hex_b3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothModuleFiniteRankStatement
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilThetaImaginaryScalarStatement
import Definitions.hex_60.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilThetaImaginaryVanishStatement
import Definitions.hex_83.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelCenterFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.ThKZFinSmall

theorem GlobalTheory.ThKZFinSmall.dop_sum {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} {z : List (ℝ → GAd σ J) →₀ ℂ} (hz : ∀ l ∈ z.support, ∀ γ ∈ l, IsRealLine σ J γ)
    {ι : Type} (s : Finset ι) (ψ : ι → GAd σ J → ℂ) (hψ : ∀ i ∈ s, IsSm σ J (ψ i)) :
    dop z (∑ i ∈ s, ψ i) = ∑ i ∈ s, dop z (ψ i) := by sorry
