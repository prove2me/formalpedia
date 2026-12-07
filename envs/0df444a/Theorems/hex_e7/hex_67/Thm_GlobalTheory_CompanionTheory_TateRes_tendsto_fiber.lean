-- Prove2me | Theorems.hex_e7.hex_67.Thm_GlobalTheory_CompanionTheory_TateRes_tendsto_fiber
-- name    : GlobalTheory.CompanionTheory.TateRes.tendsto_fiber
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:08:45.701022+00:00
-- url     : https://prove2.me/theorems/e76782d3-cf86-554d-82f2-d657e9882530
-- title:
--   Tate Res: tendsto fiber
-- statement:
--   The Tate Res construction uses the tendsto fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L347-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L347-L403

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_17.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralFormula
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global GroundTheory.Global.IdeleGroup PositivityTheory.Rg.Base1
open scoped ENNReal NNReal NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateRes
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.TateRes.tendsto_fiber (hF : IsTotallyReal F) {θ : ℝ →+* HeckeCharacterZeroLocus.SiegelWeilU.Ainf F} (hθ : Continuous θ) {r : ℝ → IdeleGroup F}
    (hr : IsRay θ r) (w : InfinitePlace F) (H : Subgroup (IdeleGroup F)) (hHo : IsOpen (H : Set (IdeleGroup F)))
    (hHi : H.index ≠ 0) (hpr : ∀ t : Fˣ, pr t ∈ H) (hrH : ∀ δ : ℝ, 0 < δ → r δ ∈ H) {f : IdeleGroup F → ℝ≥0∞}
    (hf : Measurable f) {c : ℝ≥0∞} (hA : Asym r H f c) :
    Tendsto (fun y : ℝ => ENNReal.ofReal (Real.exp y) * ∫⁻ u in normOneFundamentalDomain F,
        th f ((u : IdeleGroup F) * moduleSection w (expPos y)) ∂normOneMeasure F) atBot
      (𝓝 (c * (normOneMeasure F (normOneFundamentalDomain F) / (H.index : ℝ≥0∞)))) := by sorry
