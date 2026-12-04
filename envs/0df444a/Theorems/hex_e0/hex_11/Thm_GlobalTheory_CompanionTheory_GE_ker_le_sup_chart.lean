-- Prove2me | Theorems.hex_e0.hex_11.Thm_GlobalTheory_CompanionTheory_GE_ker_le_sup_chart
-- name    : GlobalTheory.CompanionTheory.GE.ker_le_sup_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:00:24.760915+00:00
-- url     : https://prove2.me/theorems/e011dbdf-33ef-5c31-a6cc-09a55db7487c
-- title:
--   GE: ker le sup chart
-- statement:
--   The GE construction uses the ker le sup chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousIdealLeThickening.lean#L45-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousIdealLeThickening.lean#L45-L77

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_c8.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemVanishingIdealIffKillsFormStatement
import Definitions.hex_0c.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartVanishingKillsFormMulPowStatement
import Definitions.hex_c3.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullbackOfKernelSupStatement
import Definitions.hex_7d.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningSectionHomogeneousFormStatement
import Definitions.hex_dc.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealLeThickening
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
variable {R : Type} [CommRing R] {N : ℕ}

theorem GlobalTheory.CompanionTheory.GE.ker_le_sup_chart {Y : Scheme.{0}} (I : Ideal R) (e : ℕ)
    (J : Ideal (MvPolynomial (Fin (N + 1)) R)) (hJ : HomogIdeal J)
    (φ : Y ⟶ PSpace R N) [QuasiCompact φ]
    (hge : ∀ f ∈ vanIdeal φ, ∀ k, ∃ m : ℕ, X k ^ m * f ∈
      J ⊔ (I ^ (e + 1)).map (C : R →+* MvPolynomial (Fin (N + 1)) R))
    (k : Fin (N + 1)) :
    (Scheme.Hom.ker φ).ideal ⟨GlobalTheory.ProjSpace.chart R N k, GlobalTheory.ProjSpace.isAffineOpen_chart R N k⟩ ≤
      (Scheme.Hom.ker (GlobalTheory.ProjSpace.vPlusι (homogOf J hJ))).ideal
          ⟨GlobalTheory.ProjSpace.chart R N k, GlobalTheory.ProjSpace.isAffineOpen_chart R N k⟩ ⊔
        (Scheme.Hom.ker (thickι R I N e)).ideal
          ⟨GlobalTheory.ProjSpace.chart R N k, GlobalTheory.ProjSpace.isAffineOpen_chart R N k⟩ := by sorry
