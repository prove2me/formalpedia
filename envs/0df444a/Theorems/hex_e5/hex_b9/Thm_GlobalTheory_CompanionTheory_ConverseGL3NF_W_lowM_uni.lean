-- Prove2me | Theorems.hex_e5.hex_b9.Thm_GlobalTheory_CompanionTheory_ConverseGL3NF_W_lowM_uni
-- name    : GlobalTheory.CompanionTheory.ConverseGL3NF.W_lowM_uni
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:04.21268+00:00
-- url     : https://prove2.me/theorems/e5b9f352-30fe-5462-94e2-b2cb396f7682
-- title:
--   Converse GL3 NF: W low M uni
-- statement:
--   The Converse GL3 NF construction uses the W low M uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Gl3ConstantTermUnipotent.lean#L143-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Gl3ConstantTermUnipotent.lean#L143-L149

import Mathlib
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_eb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl3ConstantTermUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open GroundTheory.Automorphic.FourierWhittaker
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConverseGL3NF
variable {K : Type} [Field K] [NumberField K]
local notation "A" => algebraMap K 𝔸[K]

theorem GlobalTheory.CompanionTheory.ConverseGL3NF.W_lowM_uni {W : G3K K → ℂ}
    (hpsi : ∀ x y z g, W (uni x y z * g) = (adelicChar K (x + z) : ℂ) * W g)
    (γ : GL (Fin 2) K) (c z : 𝔸[K]) (g : G3K K) :
    W (diaK (e1 K γ) * (lowM c * uni 0 0 z * g)) =
      (adelicChar K (A (γ.val 1 1) * z) : ℂ) * W (diaK (e1 K γ) * (lowM c * g)) := by sorry
